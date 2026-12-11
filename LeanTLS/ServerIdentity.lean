import LeanTLS.ServerMessages
import LeanTLS.X509
/-!
# The server's own certificate chain: checks and choice (RFC 8446 §4.2.3, §4.4.2.2)

A server may hold several identities for one name (for example an ECDSA and an RSA chain, or a
chain signed with SHA-256 and an older one signed with SHA-1). Before using one, the server
checks it against what the client advertised, and chooses (`selectIdentity`):

1. only identities whose key signs with a scheme in the client's signature_algorithms and whose
   leaf allows digitalSignature when it has a keyUsage extension are usable (§4.4.2.2);
2. among those, it prefers a chain whose every certificate is signed with an algorithm the
   client advertised in signature_algorithms_cert (or signature_algorithms when that is absent;
   self-issued certificates are exempt, §4.4.2.2), first one that uses no SHA-1 at all, then any
   such chain (§4.2.3: no SHA-1 certificate unless no valid chain can be produced without it);
3. otherwise a fallback chain (§4.4.2.2 "SHOULD continue the handshake by sending the client a
   certificate chain of its choice"): first one without SHA-1, and one with SHA-1 only when the
   client advertised a SHA-1 scheme ("MUST NOT do so otherwise");
4. if nothing is left, the handshake is refused with `handshake_failure` (40).

The facts about the choice are proved for all inputs below (`selectIdentity_some`,
`selectIdentity_none`); `Server.acceptWith` decides with `serverDecide`.

A certificate's signature algorithm is mapped to TLS 1.3 SignatureScheme code points by
`sigSchemesOf`: by the signature algorithm and hash, as OpenSSL does for chains; for ECDSA the
curve of the issuer's key is not compared, and an RSASSA-PSS signature matches both the
`rsa_pss_rsae_*` and the `rsa_pss_pss_*` scheme with its hash. A certificate that cannot be
parsed, or has an algorithm with no TLS 1.3 code point, matches no scheme and counts as using
SHA-1 (it is not known not to).
-/
namespace LeanTLS.TLS13

/-! ## Certificate signature algorithms as TLS 1.3 SignatureSchemes -/

def OID_RSA_SHA1 := "1.2.840.113549.1.1.5"
def OID_RSA_SHA256 := "1.2.840.113549.1.1.11"
def OID_RSA_SHA384 := "1.2.840.113549.1.1.12"
def OID_RSA_SHA512 := "1.2.840.113549.1.1.13"
def OID_ECDSA_SHA1 := "1.2.840.10045.4.1"
def OID_ECDSA_SHA256 := "1.2.840.10045.4.3.2"
def OID_ECDSA_SHA384 := "1.2.840.10045.4.3.3"
def OID_ECDSA_SHA512 := "1.2.840.10045.4.3.4"
def OID_ED25519 := "1.3.101.112"
def OID_ED448 := "1.3.101.113"

/-- The SignatureScheme code points (RFC 8446 §4.2.3) naming the algorithm of a certificate
signature with algorithm identifier `sigAlg` (RFC 3279, RFC 4055, RFC 5758, RFC 8410) and, for
id-RSASSA-PSS, parameters `pss` (hash, salt length). -/
def sigSchemesOf (sigAlg : String) (pss : Option (RSA.Hash × Nat)) : List Nat :=
  if sigAlg = OID_RSA_SHA1 then [0x0201]
  else if sigAlg = OID_RSA_SHA256 then [0x0401]
  else if sigAlg = OID_RSA_SHA384 then [0x0501]
  else if sigAlg = OID_RSA_SHA512 then [0x0601]
  else if sigAlg = OID_ECDSA_SHA1 then [0x0203]
  else if sigAlg = OID_ECDSA_SHA256 then [0x0403]
  else if sigAlg = OID_ECDSA_SHA384 then [0x0503]
  else if sigAlg = OID_ECDSA_SHA512 then [0x0603]
  else if sigAlg = OID_ED25519 then [0x0807]
  else if sigAlg = OID_ED448 then [0x0808]
  else if sigAlg = X509.OID_RSA_PSS then
    match pss with
    | some (.sha256, _) => [0x0804, 0x0809]
    | some (.sha384, _) => [0x0805, 0x080a]
    | some (.sha512, _) => [0x0806, 0x080b]
    | none => []
  else []

/-- The SHA-1 SignatureSchemes (§4.2.3 "Legacy algorithms"): rsa_pkcs1_sha1 (0x0201) and
ecdsa_sha1 (0x0203). -/
def isSha1Scheme (s : Nat) : Bool := s == 0x0201 || s == 0x0203

/-- What the choice needs to know about one certificate of a chain. -/
structure CertInfo where
  /-- The SignatureSchemes naming its signature algorithm (`sigSchemesOf`). -/
  schemes : List Nat
  /-- subject = issuer: self-issued, the shape of a trust anchor; §4.4.2.2 exempts these from
      the advertised-algorithm rule. -/
  selfIssued : Bool

def CertInfo.ofCert (c : X509.Cert) : CertInfo :=
  { schemes := sigSchemesOf c.sigAlg c.pss, selfIssued := c.subject == c.issuer }

/-- A certificate of the server's chain, as DER: parsed by `X509.parse`; one that does not
parse matches no scheme and is not self-issued. -/
def certInfoOf (der : ByteArray) : CertInfo :=
  match X509.parse der with
  | .ok c => CertInfo.ofCert c
  | .error _ => { schemes := [], selfIssued := false }

/-- What the choice needs to know about one identity. -/
structure IdInfo where
  /-- The SignatureScheme its private key signs CertificateVerify with. -/
  scheme : Nat
  /-- The leaf's keyUsage bits (`none`: no keyUsage extension). -/
  keyUsage : Option Nat
  /-- Every certificate the server sends, leaf first. -/
  certs : List CertInfo

/-- An identity with key scheme `scheme` and chain `chain` (DER, leaf first); `none` when the
chain is empty or its leaf does not parse (such an identity is never used). -/
def idInfoOf (scheme : Nat) (chain : List ByteArray) : Option IdInfo :=
  match chain with
  | [] => none
  | leafDer :: _ =>
    match X509.parse leafDer with
    | .ok leaf => some { scheme, keyUsage := leaf.keyUsage, certs := chain.map certInfoOf }
    | .error _ => none

/-! ## The conditions of §4.2.3 and §4.4.2.2 -/

/-- The schemes the client accepts in certificates (§4.2.3): signature_algorithms_cert when it
sent one, otherwise signature_algorithms ("If no "signature_algorithms_cert" extension is
present, then the "signature_algorithms" extension also applies to signatures appearing in
certificates"). -/
def advertisedCert (sigAlgs : List Nat) (sigAlgsCert : Option (List Nat)) : List Nat :=
  sigAlgsCert.getD sigAlgs

/-- keyUsage allows digitalSignature (RFC 5280 §4.2.1.3, bit 0), or there is no keyUsage. -/
def kuSigns (ku : Option Nat) : Bool := ku.all fun k => k &&& X509.KU_DIGITAL_SIGNATURE != 0

/-- §4.4.2.2: the key signs with a scheme in signature_algorithms, and the leaf allows signing. -/
def IdInfo.keyOk (sigAlgs : List Nat) (i : IdInfo) : Bool :=
  sigAlgs.contains i.scheme && kuSigns i.keyUsage

/-- The certificate is self-issued, or signed with an algorithm in `adv`. -/
def CertInfo.signedIn (adv : List Nat) (c : CertInfo) : Bool :=
  c.selfIssued || c.schemes.any adv.contains

/-- §4.4.2.2: every certificate of the chain passes `signedIn`. -/
def IdInfo.chainIn (adv : List Nat) (i : IdInfo) : Bool := i.certs.all (·.signedIn adv)

/-- The certificate's signature algorithm is known, and is not a SHA-1 one. -/
def CertInfo.sha1Free (c : CertInfo) : Bool := !c.schemes.isEmpty && !c.schemes.any isSha1Scheme

/-- No certificate of the chain (self-issued ones included) is signed with SHA-1, or with an
algorithm not known to avoid it. -/
def IdInfo.sha1Free (i : IdInfo) : Bool := i.certs.all (·.sha1Free)

/-- §4.4.2.2 "if the client's advertisement permits it": the client advertised a SHA-1 scheme. -/
def sha1Permitted (adv : List Nat) : Bool := adv.any isSha1Scheme

/-- The server's choice among its identities `cands` for a ClientHello with these
signature_algorithms / signature_algorithms_cert (see the module docstring for the order). -/
def selectIdentity (sigAlgs : List Nat) (sigAlgsCert : Option (List Nat))
    (cands : List (α × IdInfo)) : Option (α × IdInfo) :=
  let adv := advertisedCert sigAlgs sigAlgsCert
  let us := cands.filter (fun x => x.2.keyOk sigAlgs)
  (us.find? (fun x => x.2.chainIn adv && x.2.sha1Free)).or
    ((us.find? (fun x => x.2.chainIn adv)).or
      ((us.find? (fun x => x.2.sha1Free)).or
        (if sha1Permitted adv then us.head? else none)))

/-- The server's decision on a ClientHello with identities `cands`: the identity
(`selectIdentity`) and, with its key's scheme, `serverChoice`. When no identity can be used,
the alert is the one `checkClientHello` gives, else `protocol_version` (70) for a client
without TLS 1.3, else `handshake_failure` (40). `Server.acceptWith` calls exactly this. -/
def serverDecide (ch : ClientHello) (cands : List (α × IdInfo)) : Option (α × IdInfo) × Choice :=
  match selectIdentity ch.sigAlgs ch.sigAlgsCert cands with
  | some x => (some x, serverChoice ch x.2.scheme)
  | none => (none, .alert (match checkClientHello ch with
      | some a => a
      | none => if ch.versions.contains 0x0304 then 40 else 70))

/-! ## Facts (all inputs) -/

theorem mem_filter_keyOk {sigAlgs : List Nat} {cands : List (α × IdInfo)} {y : α × IdInfo} :
    y ∈ cands.filter (fun x => x.2.keyOk sigAlgs) ↔ y ∈ cands ∧ y.2.keyOk sigAlgs = true := by
  simp [List.mem_filter]

/-- **What the chosen identity satisfies.** It is one of the candidates; its key signs with a
scheme the client offered and its leaf allows digitalSignature (§4.4.2.2); if any usable
candidate has a chain signed only with advertised algorithms, the chosen chain is one
(§4.4.2.2); if the chosen chain uses SHA-1, no usable candidate has an advertised chain without
SHA-1, and if moreover the chosen chain is not advertised, no usable candidate is SHA-1-free at
all (§4.2.3); a fallback chain (not advertised) with SHA-1 is chosen only if the client
advertised a SHA-1 scheme (§4.4.2.2). -/
theorem selectIdentity_some (sigAlgs : List Nat) (sac : Option (List Nat))
    (cands : List (α × IdInfo)) (x : α × IdInfo)
    (h : selectIdentity sigAlgs sac cands = some x) :
    x ∈ cands ∧ x.2.keyOk sigAlgs = true ∧
    ((∃ y ∈ cands, y.2.keyOk sigAlgs = true ∧ y.2.chainIn (advertisedCert sigAlgs sac) = true) →
      x.2.chainIn (advertisedCert sigAlgs sac) = true) ∧
    (x.2.sha1Free = false →
      (∀ y ∈ cands, y.2.keyOk sigAlgs = true →
        ¬ (y.2.chainIn (advertisedCert sigAlgs sac) = true ∧ y.2.sha1Free = true)) ∧
      (x.2.chainIn (advertisedCert sigAlgs sac) = false →
        ∀ y ∈ cands, y.2.keyOk sigAlgs = true → y.2.sha1Free = false)) ∧
    (x.2.chainIn (advertisedCert sigAlgs sac) = false → x.2.sha1Free = false →
      sha1Permitted (advertisedCert sigAlgs sac) = true) := by
  unfold selectIdentity at h
  simp only at h
  generalize advertisedCert sigAlgs sac = adv at h ⊢
  generalize hus : cands.filter (fun x => x.2.keyOk sigAlgs) = us at h
  have hmem : ∀ y, y ∈ us ↔ y ∈ cands ∧ y.2.keyOk sigAlgs = true := by
    intro y; rw [← hus]; exact mem_filter_keyOk
  have none_imp : ∀ (p : α × IdInfo → Bool), us.find? p = none →
      ∀ y ∈ cands, y.2.keyOk sigAlgs = true → p y = false := by
    intro p hp y hy hk
    have := List.find?_eq_none.mp hp y ((hmem y).2 ⟨hy, hk⟩)
    simpa using this
  cases h1 : us.find? (fun x => x.2.chainIn adv && x.2.sha1Free) with
  | some x1 =>
    rw [h1] at h
    simp only [Option.some_or, Option.some.injEq] at h
    subst h
    have hm := (hmem _).1 (List.mem_of_find?_eq_some h1)
    have hp := List.find?_some h1
    simp only [Bool.and_eq_true] at hp
    refine ⟨hm.1, hm.2, fun _ => hp.1, fun hs => by simp [hp.2] at hs, fun hc => by simp [hp.1] at hc⟩
  | none =>
    rw [h1] at h
    simp only [Option.none_or] at h
    have n1 := none_imp _ h1
    cases h2 : us.find? (fun x => x.2.chainIn adv) with
    | some x2 =>
      rw [h2] at h
      simp only [Option.some_or, Option.some.injEq] at h
      have hx := h.symm
      subst hx
      have hm := (hmem _).1 (List.mem_of_find?_eq_some h2)
      have hp : x.2.chainIn adv = true := by simpa using List.find?_some h2
      refine ⟨hm.1, hm.2, fun _ => hp, fun _ => ⟨?_, fun hc => by simp [hp] at hc⟩,
        fun hc => by simp [hp] at hc⟩
      intro y hy hk ⟨hc, hs⟩
      have := n1 y hy hk
      simp [hc, hs] at this
    | none =>
      rw [h2] at h
      simp only [Option.none_or] at h
      have n2 := none_imp _ h2
      have noAdv : ¬ ∃ y ∈ cands, y.2.keyOk sigAlgs = true ∧ y.2.chainIn adv = true := by
        rintro ⟨y, hy, hk, hc⟩
        have := n2 y hy hk
        simp [hc] at this
      cases h3 : us.find? (fun x => x.2.sha1Free) with
      | some x3 =>
        rw [h3] at h
        simp only [Option.some_or, Option.some.injEq] at h
        have hx := h.symm
        subst hx
        have hm := (hmem _).1 (List.mem_of_find?_eq_some h3)
        have hp : x.2.sha1Free = true := by simpa using List.find?_some h3
        exact ⟨hm.1, hm.2, fun e => absurd e noAdv, fun hs => by simp [hp] at hs,
          fun _ hs => by simp [hp] at hs⟩
      | none =>
        rw [h3] at h
        simp only [Option.none_or] at h
        have n3 := none_imp _ h3
        split at h
        · rename_i hperm
          have hx : x ∈ us := by
            cases hu : us with
            | nil => rw [hu] at h; cases h
            | cons u us' =>
              rw [hu] at h
              simp only [List.head?_cons, Option.some.injEq] at h
              subst h; simp
          have hm := (hmem _).1 hx
          refine ⟨hm.1, hm.2, fun e => absurd e noAdv, fun _ => ⟨?_, fun _ => ?_⟩,
            fun _ _ => hperm⟩
          · intro y hy hk ⟨hc, _⟩
            exact noAdv ⟨y, hy, hk, hc⟩
          · intro y hy hk
            exact n3 y hy hk
        · cases h

/-- **When the server refuses** (`selectIdentity` gives nothing): exactly when every usable
candidate (key and keyUsage acceptable) has a chain that is neither signed only with advertised
algorithms nor free of SHA-1, and the client did not advertise a SHA-1 scheme (vacuously when
no candidate is usable). So the server never refuses while a chain the RFC allows it to send
exists. -/
theorem selectIdentity_none (sigAlgs : List Nat) (sac : Option (List Nat))
    (cands : List (α × IdInfo)) :
    selectIdentity sigAlgs sac cands = none ↔
      ∀ y ∈ cands, y.2.keyOk sigAlgs = true →
        y.2.chainIn (advertisedCert sigAlgs sac) = false ∧ y.2.sha1Free = false ∧
        sha1Permitted (advertisedCert sigAlgs sac) = false := by
  unfold selectIdentity
  simp only
  generalize advertisedCert sigAlgs sac = adv
  generalize hus : cands.filter (fun x => x.2.keyOk sigAlgs) = us
  have hmem : ∀ y, y ∈ us ↔ y ∈ cands ∧ y.2.keyOk sigAlgs = true := by
    intro y; rw [← hus]; exact mem_filter_keyOk
  constructor
  · intro h y hy hk
    have hyu := (hmem y).2 ⟨hy, hk⟩
    cases h1 : us.find? (fun x => x.2.chainIn adv && x.2.sha1Free) with
    | some _ => rw [h1] at h; simp at h
    | none =>
      rw [h1] at h
      cases h2 : us.find? (fun x => x.2.chainIn adv) with
      | some _ => rw [h2] at h; simp at h
      | none =>
        rw [h2] at h
        cases h3 : us.find? (fun x => x.2.sha1Free) with
        | some _ => rw [h3] at h; simp at h
        | none =>
          rw [h3] at h
          have c2 : y.2.chainIn adv = false := by
            simpa using List.find?_eq_none.mp h2 y hyu
          have c3 : y.2.sha1Free = false := by
            simpa using List.find?_eq_none.mp h3 y hyu
          refine ⟨c2, c3, ?_⟩
          cases hp : sha1Permitted adv
          · rfl
          · exfalso
            simp only [hp, Option.none_or, ite_true] at h
            cases hu : us with
            | nil => rw [hu] at hyu; simp at hyu
            | cons u _ => rw [hu] at h; simp at h
  · intro h
    have all : ∀ y ∈ us, y.2.chainIn adv = false ∧ y.2.sha1Free = false ∧
        sha1Permitted adv = false := fun y hy => by
      obtain ⟨a, b⟩ := (hmem y).1 hy
      exact h y a b
    have h1 : us.find? (fun x => x.2.chainIn adv && x.2.sha1Free) = none :=
      List.find?_eq_none.mpr fun y hy => by simp [(all y hy).1]
    have h2 : us.find? (fun x => x.2.chainIn adv) = none :=
      List.find?_eq_none.mpr fun y hy => by simp [(all y hy).1]
    have h3 : us.find? (fun x => x.2.sha1Free) = none :=
      List.find?_eq_none.mpr fun y hy => by simp [(all y hy).2.1]
    rw [h1, h2, h3]
    simp only [Option.none_or]
    cases hu : us with
    | nil => simp
    | cons u _ =>
      have := (all u (by rw [hu]; simp)).2.2
      simp [this]

/-- **The decision `Server.acceptWith` acts on.** An `accept` or `retry` comes with a chosen
identity `x` (so `selectIdentity_some` applies to it), and is `serverChoice` for the scheme of
`x`'s key (so T23 and T23d apply); every alert is one of protocol_version, illegal_parameter,
missing_extension, handshake_failure, no_application_protocol. -/
theorem serverDecide_spec (ch : ClientHello) (cands : List (α × IdInfo)) :
    (∀ c, (serverDecide ch cands).2 = c → (∀ a, c ≠ .alert a) →
      ∃ x, selectIdentity ch.sigAlgs ch.sigAlgsCert cands = some x ∧
        (serverDecide ch cands).1 = some x ∧ serverChoice ch x.2.scheme = c) ∧
    (∀ a, (serverDecide ch cands).2 = .alert a → a ∈ [70, 47, 109, 40, 120]) := by
  have hc : ∀ b, checkClientHello ch = some b → b ∈ [70, 47, 109] := by
    intro b hb
    revert hb
    unfold checkClientHello
    repeat' split
    all_goals (intro hb; cases hb; try simp)
  have hn : ∀ s a, negotiate ch s = .alert a → a ∈ [70, 40, 120, 47] := by
    intro s a
    unfold negotiate
    repeat' split
    all_goals (intro hb; cases hb; try simp)
  constructor
  · intro c hc' hna
    unfold serverDecide at hc' ⊢
    split at hc'
    · rename_i x hx
      exact ⟨x, hx, by simp [hx], by simpa [hx] using hc'⟩
    · exact absurd hc'.symm (hna _)
  · intro a ha
    unfold serverDecide at ha
    split at ha
    · unfold serverChoice at ha
      split at ha
      · rename_i b hb
        cases ha
        have := hc a hb
        simp at this ⊢; omega
      · have := hn _ _ ha
        simp at this ⊢; omega
    · simp only [Choice.alert.injEq] at ha
      split at ha
      · rename_i b hb
        subst ha
        have := hc _ hb
        simp at this ⊢; omega
      · split at ha <;> (subst ha; simp)

/-- `idInfoOf` reads the chain as described: the key's scheme, the leaf's keyUsage (the leaf is
the first certificate, which must parse), and `certInfoOf` of every certificate in order. -/
theorem idInfoOf_some (scheme : Nat) (chain : List ByteArray) (i : IdInfo)
    (h : idInfoOf scheme chain = some i) :
    ∃ leafDer leaf, chain.head? = some leafDer ∧ X509.parse leafDer = .ok leaf ∧
      i.scheme = scheme ∧ i.keyUsage = leaf.keyUsage ∧ i.certs = chain.map certInfoOf := by
  unfold idInfoOf at h
  split at h
  · cases h
  · rename_i leafDer rest
    split at h
    · rename_i leaf hl
      cases h
      exact ⟨leafDer, leaf, rfl, hl, rfl, rfl, rfl⟩
    · cases h

end LeanTLS.TLS13
