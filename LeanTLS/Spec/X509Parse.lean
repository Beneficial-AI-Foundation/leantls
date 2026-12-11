import LeanTLS.Spec.X509Props
import LeanTLS.Der.X509Props
import LeanTLS.Der.Sec1
/-!
# X.509: what `parse` guarantees (∀-theorems, kernel-checked)

`X509.parse` = `Der.parseCertificate` (sound and complete for the DER encodings of RFC 5280
certificates, `Der.parseCertificate_iff`) followed by `toCert`. Proved here, for every input:

* `parse_wf`: an accepted certificate is the DER encoding of a well-formed `Der.Certificate`
  (so: DER only, no trailing bytes, real dates, outer signatureAlgorithm = TBS signature);
* `parse_tbs`: the bytes whose signature is checked (`Cert.tbs`) are exactly the encoding of
  the TBSCertificate field, the first field after the outer header;
* `parse_exts_wf`: every basicConstraints, keyUsage, subjectAltName, extendedKeyUsage and
  nameConstraints extension of an accepted certificate is the DER encoding of a well-formed value
  of its RFC 5280 type (a malformed one is a rejection, critical or not);
* `parse_rsa_key` / `parse_ec_key`: an RSA key comes from an rsaEncryption SPKI with NULL
  parameters and is inside the size policy; an EC key is a valid P-256 or P-384 point
  (SEC1 §2.3.4, `Der.decodePoint_iff`);
* `rsaKeyOk_cost`: such a key's verification exponentiation takes at most 32 square-and-multiply
  steps on numbers below `2^8192`; `poolOf_keys` applies it to every certificate path building
  looks at;
* `verifyWith_alg`, `parse_signedBy_alg`: a signature is accepted only for the seven algorithms
  of `sigAlgNames` (no MD5, no SHA-1); `decPss_salt`: a PSS certificate signature has salt
  length = hash length;
* `parse_v3_of_names`: a certificate with subjectAltName entries is X.509 v3.
-/
namespace LeanTLS.X509
open Der

/-! ## bytes -/

theorem octets_toBytes (l : List Nat) (h : ∀ x ∈ l, x < 256) : octets (toBytes l) = l := by
  unfold octets toBytes
  simp only [List.toList_toArray, List.map_map]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro x hx
  show (x.toUInt8).toNat = x
  simp only [Nat.toUInt8, UInt8.toNat_ofNat]
  exact Nat.mod_eq_of_lt (h x hx)

/-! ## extensions -/

theorem applyExt_core {c e c'} (h : applyExt c e = .ok c') :
    c'.der = c.der ∧ c'.tbs = c.tbs ∧ c'.sigAlg = c.sigAlg ∧ c'.signature = c.signature ∧
      c'.key = c.key ∧ c'.pss = c.pss := by
  unfold applyExt at h
  repeat' split at h
  all_goals (cases h <;> simp)

theorem applyExts_core : ∀ (es : List Ext) (c c' : Cert), applyExts c es = .ok c' →
    c'.der = c.der ∧ c'.tbs = c.tbs ∧ c'.sigAlg = c.sigAlg ∧ c'.signature = c.signature ∧
      c'.key = c.key ∧ c'.pss = c.pss
  | [], c, c', h => by cases h; simp
  | e :: es, c, c', h => by
    unfold applyExts at h
    split at h
    · rename_i c1 h1
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := applyExt_core h1
      obtain ⟨b1, b2, b3, b4, b5, b6⟩ := applyExts_core es c1 c' h
      exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩
    · cases h

theorem applyExts_each : ∀ (es : List Ext) (c c' : Cert), applyExts c es = .ok c' →
    ∀ e ∈ es, ∃ c0 c1, applyExt c0 e = .ok c1
  | [], _, _, _ => by simp
  | e :: es, c, c', h => by
    unfold applyExts at h
    split at h
    · rename_i c1 h1
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨c, c1, h1⟩
      · exact applyExts_each es c1 c' h x hx
    · cases h

/-- **Fail-closed extensions.** If `applyExt` accepts an extension LeanTLS acts on, its value is
    exactly one DER value of the RFC 5280 type, well formed. -/
theorem applyExt_wf {c e c'} (h : applyExt c e = .ok c') :
    (e.oid = oidBasicConstraints → ∃ b, (bcV b).WF ∧ e.value = (bcV b).encode) ∧
    (e.oid = oidKeyUsage → ∃ b, KuWF b ∧ (bitsV b).WF ∧ e.value = (bitsV b).encode) ∧
    (e.oid = oidSubjectAltName → ∃ l, SanWF l ∧ (sanV l).WF ∧ e.value = (sanV l).encode) ∧
    (e.oid = oidExtKeyUsage → ∃ l, EkuWF l ∧ (ekuV l).WF ∧ e.value = (ekuV l).encode) ∧
    (e.oid = oidNameConstraints → ∃ n, NConsWF n ∧ (ncV n).WF ∧ e.value = (ncV n).encode) := by
  unfold applyExt at h
  refine ⟨fun ho => ?_, fun ho => ?_, fun ho => ?_, fun ho => ?_, fun ho => ?_⟩
  · rw [if_pos ho] at h
    split at h
    · rename_i b hb
      obtain ⟨v, hv, he, hd⟩ := (decValue_iff _ _ _).1 hb
      obtain rfl := (decBC_iff _ _).1 hd
      exact ⟨b, hv, he⟩
    · cases h
  · rw [if_neg (by rw [ho]; decide), if_pos ho] at h
    split at h
    · rename_i b hb
      obtain ⟨v, hv, he, hd⟩ := (decValue_iff _ _ _).1 hb
      obtain ⟨hk, rfl⟩ := (decKU_iff _ _).1 hd
      exact ⟨b, hk, hv, he⟩
    · cases h
  · rw [if_neg (by rw [ho]; decide), if_neg (by rw [ho]; decide), if_pos ho] at h
    split at h
    · rename_i l hl
      obtain ⟨v, hv, he, hd⟩ := (decValue_iff _ _ _).1 hl
      obtain ⟨hk, rfl⟩ := (decSAN_iff _ _).1 hd
      exact ⟨l, hk, hv, he⟩
    · cases h
  · rw [if_neg (by rw [ho]; decide), if_neg (by rw [ho]; decide), if_neg (by rw [ho]; decide),
      if_pos ho] at h
    split at h
    · rename_i l hl
      obtain ⟨v, hv, he, hd⟩ := (decValue_iff _ _ _).1 hl
      obtain ⟨hk, rfl⟩ := (decEKU_iff _ _).1 hd
      exact ⟨l, hk, hv, he⟩
    · cases h
  · rw [if_neg (by rw [ho]; decide), if_neg (by rw [ho]; decide), if_neg (by rw [ho]; decide),
      if_neg (by rw [ho]; decide), if_pos ho] at h
    split at h
    · rename_i n hn
      obtain ⟨v, hv, he, hd⟩ := (decValue_iff _ _ _).1 hn
      obtain ⟨hk, rfl⟩ := (decNC_iff _ _).1 hd
      exact ⟨n, hk, hv, he⟩
    · cases h

/-! ## toCert -/

theorem toCert_ok {der : ByteArray} {C : Certificate} {c : Cert} (h : toCert der C = .ok c) :
    C.sig.unused = 0 ∧ spkiKey C.tbs.spki = .ok c.key ∧ c.der = der ∧
      c.tbs = toBytes (tbsV C.tbs).encode ∧ c.sigAlg = algName C.sigAlg.oid ∧
      c.signature = toBytes C.sig.bytes ∧
      (c.sigAlg = OID_RSA_PSS → ∃ p, C.sigAlg.params.bind decPss = some p ∧ c.pss = some p) ∧
      (∀ e ∈ C.tbs.exts.getD [], ∃ c0 c1, applyExt c0 e = .ok c1) ∧
      (C.tbs.exts = none → c.dnsNames = [] ∧ c.ipAddrs = []) := by
  unfold toCert at h
  split at h
  · cases h
  rename_i hu
  split at h
  · cases h
  rename_i key hk
  simp only at h
  split at h
  · cases h
  rename_i pss hpss
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := applyExts_core _ _ _ h
  simp only at h1 h2 h3 h4 h5 h6
  refine ⟨by simpa using hu, by rw [h5]; exact hk, h1, h2, h3, h4, ?_, applyExts_each _ _ _ h, ?_⟩
  rotate_left
  · intro hn
    rw [hn] at h
    simp only [Option.getD_none, applyExts, Except.ok.injEq] at h
    subst h; exact ⟨rfl, rfl⟩
  intro hp
  rw [h3] at hp
  rw [if_pos hp] at hpss
  split at hpss
  · rename_i p hp'
    cases hpss
    exact ⟨p, hp', h6⟩
  · cases hpss

theorem parse_ok {der : ByteArray} {c : Cert} (h : parse der = .ok c) :
    ∃ C, parseCertificate (octets der) = some C ∧ toCert der C = .ok c := by
  unfold parse at h
  split at h
  · rename_i C hC; exact ⟨C, hC, h⟩
  · cases h

/-- **Accepted certificates are DER encodings of well-formed RFC 5280 certificates.** -/
theorem parse_wf {der : ByteArray} {c : Cert} (h : parse der = .ok c) :
    ∃ C : Certificate, C.WF ∧ (certV C).WF ∧ octets der = (certV C).encode ∧ toCert der C = .ok c := by
  obtain ⟨C, hC, ht⟩ := parse_ok h
  obtain ⟨h1, h2, h3⟩ := (parseCertificate_iff _ _).1 hC
  exact ⟨C, h1, h2, h3, ht⟩

/-- **The signed bytes are exactly the TBSCertificate.** `c.tbs` (what `signedBy` checks the
    signature over) is the encoding of the certificate's first field, the bytes right after the
    outer SEQUENCE header, followed by the signatureAlgorithm and signatureValue fields and
    nothing else. -/
theorem parse_tbs {der : ByteArray} {c : Cert} (h : parse der = .ok c) :
    ∃ C : Certificate, C.WF ∧ (certV C).WF ∧ octets der = (certV C).encode ∧
      octets c.tbs = (tbsV C.tbs).encode ∧
      octets der = [0x30] ++ encLen (encodeAll [tbsV C.tbs, algV C.sigAlg, bitsV C.sig]).length ++
        octets c.tbs ++ (algV C.sigAlg).encode ++ (bitsV C.sig).encode := by
  obtain ⟨C, hC, ht⟩ := parse_ok h
  obtain ⟨h1, h2, h3⟩ := (parseCertificate_iff _ _).1 hC
  have hlt := octets_lt der
  have he : octets der = [0x30] ++ encLen (encodeAll [tbsV C.tbs, algV C.sigAlg, bitsV C.sig]).length ++
      (tbsV C.tbs).encode ++ (algV C.sigAlg).encode ++ (bitsV C.sig).encode := by
    rw [h3]; simp [certV, seqV, encode_cons, encodeAll_cons, encodeAll_nil]
  have htb : octets c.tbs = (tbsV C.tbs).encode := by
    rw [toCert_ok ht |>.2.2.2.1]
    apply octets_toBytes
    intro x hx; apply hlt; rw [he]; simp [hx]
  exact ⟨C, h1, h2, h3, htb, by rw [he, htb]⟩

/-- **Every extension LeanTLS acts on is well formed** in an accepted certificate; a malformed
    basicConstraints, keyUsage, subjectAltName, extendedKeyUsage or nameConstraints value (and
    a malformed time: `parse_wf`, `Time.WF`) is a rejection. -/
theorem parse_exts_wf {der : ByteArray} {c : Cert} (h : parse der = .ok c) :
    ∃ C : Certificate, C.WF ∧ octets der = (certV C).encode ∧ ∀ e ∈ C.tbs.exts.getD [],
      (e.oid = oidBasicConstraints → ∃ b, (bcV b).WF ∧ e.value = (bcV b).encode) ∧
      (e.oid = oidKeyUsage → ∃ b, KuWF b ∧ (bitsV b).WF ∧ e.value = (bitsV b).encode) ∧
      (e.oid = oidSubjectAltName → ∃ l, SanWF l ∧ (sanV l).WF ∧ e.value = (sanV l).encode) ∧
      (e.oid = oidExtKeyUsage → ∃ l, EkuWF l ∧ (ekuV l).WF ∧ e.value = (ekuV l).encode) ∧
      (e.oid = oidNameConstraints → ∃ n, NConsWF n ∧ (ncV n).WF ∧ e.value = (ncV n).encode) := by
  obtain ⟨C, h1, _, h3, ht⟩ := parse_wf h
  refine ⟨C, h1, h3, fun e he => ?_⟩
  obtain ⟨c0, c1, hx⟩ := (toCert_ok ht).2.2.2.2.2.2.2.1 e he
  exact applyExt_wf hx

/-! ## keys -/

theorem decRsaPub_sound {v : Value} {n e : Nat} (h : decRsaPub v = some (n, e)) : v = rsaPubV n e := by
  unfold decRsaPub at h
  split at h
  · rename_i a b
    split at h
    · rename_i n' e' ha hb
      cases h
      rw [(asNat_iff _ _).1 ha, (asNat_iff _ _).1 hb]; rfl
    · cases h
  · cases h

theorem isNullParams_iff (p : Option Value) : isNullParams p = true ↔ p = some nullV := by
  cases p with
  | none => simp [isNullParams]
  | some v =>
    simp only [isNullParams, beq_iff_eq, Option.some.injEq]
    exact asNull_iff v


theorem spkiKey_rsa {s : Spki} {pk : RSA.PublicKey} (h : spkiKey s = .ok (.rsa pk)) :
    s.alg = ⟨rsaArcs, some nullV⟩ ∧ s.key.unused = 0 ∧ s.key.bytes = (rsaPubV pk.n pk.e).encode ∧
      rsaKeyOk pk.n pk.e = true := by
  unfold spkiKey at h
  split at h
  · cases h
  rename_i hu
  split at h
  · rename_i ho
    split at h
    · cases h
    rename_i hn
    split at h
    · rename_i n e hd
      split at h
      · rename_i hk
        cases h
        obtain ⟨v, hv, he, hd'⟩ := (decValue_iff _ _ _).1 hd
        refine ⟨?_, by simpa using hu, by rw [he, decRsaPub_sound hd'], hk⟩
        have := (isNullParams_iff _).1 (by simpa using hn)
        cases hs : s.alg; simp_all
      · cases h
    · cases h
  · split at h
    · split at h
      · split at h
        · split at h
          · cases h
          · cases h
        · split at h
          · split at h
            · cases h
            · cases h
          · split at h
            · split at h
              · cases h
              · cases h
            · cases h
      · cases h
    · cases h

/-- What an EC key of an accepted certificate is: a valid point (on the curve, coordinates
    below `p`, uncompressed SEC1 encoding) of P-256, P-384 or P-521, named by its curve OID. -/
def EcKeyOk (s : Spki) (cv : String) (pt : ByteArray) : Prop :=
  s.alg.oid = ecArcs ∧ s.key.unused = 0 ∧
    ((cv = OID_P256 ∧ s.alg.params = some (oidV p256Arcs) ∧
        ∃ x y, OnCurve EC.P256 x y ∧ pt = EC.P256.encodePoint x y) ∨
      (cv = OID_P384 ∧ s.alg.params = some (oidV p384Arcs) ∧
        ∃ x y, OnCurve EC.P384 x y ∧ pt = EC.P384.encodePoint x y) ∨
      (cv = OID_P521 ∧ s.alg.params = some (oidV p521Arcs) ∧
        ∃ x y, OnCurve EC.P521 x y ∧ pt = EC.P521.encodePoint x y))

theorem bind_asOid {p : Option Value} {c : List Nat} (h : p.bind asOid = some c) :
    p = some (oidV c) := by
  cases p with
  | none => cases h
  | some v => simp only [Option.bind_some] at h; rw [((asOid_iff _ _).1 h).2]

theorem point_of {cv : EC.Curve} (hp : cv.p ≤ 256 ^ cv.len) {b : ByteArray}
    (h : (cv.decodePoint b).isSome = true) : ∃ x y, OnCurve cv x y ∧ b = cv.encodePoint x y := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨x, y, -, ho, he⟩ := (decodePoint_iff cv hp b q).1 hq
  exact ⟨x, y, ho, he⟩

theorem fits521 : EC.P521.p ≤ 256 ^ EC.P521.len := by decide +kernel

theorem spkiKey_ec {s : Spki} {cv : String} {pt : ByteArray} (h : spkiKey s = .ok (.ec cv pt)) :
    EcKeyOk s cv pt := by
  unfold spkiKey at h
  split at h
  · cases h
  rename_i hu
  have hu' : s.key.unused = 0 := by simpa using hu
  split at h
  · split at h
    · cases h
    split at h
    · split at h
      · cases h
      · cases h
    · cases h
  · rename_i hr
    split at h
    · rename_i ho
      split at h
      · rename_i c hc
        have hp := bind_asOid hc
        split at h
        · rename_i h256
          split at h
          · rename_i hd
            cases h
            subst h256
            exact ⟨ho, hu', .inl ⟨rfl, hp, point_of fits256 hd⟩⟩
          · cases h
        · split at h
          · rename_i h384
            split at h
            · rename_i hd
              cases h
              subst h384
              exact ⟨ho, hu', .inr (.inl ⟨rfl, hp, point_of fits384 hd⟩)⟩
            · cases h
          · split at h
            · rename_i h521
              split at h
              · rename_i hd
                cases h
                subst h521
                exact ⟨ho, hu', .inr (.inr ⟨rfl, hp, point_of fits521 hd⟩)⟩
              · cases h
            · cases h
      · cases h
    · cases h

/-- **RSA keys of accepted certificates**: rsaEncryption with NULL parameters (RFC 8446 §4.2.3,
    RFC 3279 §2.3.1), the key the exact DER `RSAPublicKey`, modulus and exponent inside policy. -/
theorem parse_rsa_key {der : ByteArray} {c : Cert} {pk : RSA.PublicKey} (h : parse der = .ok c)
    (hk : c.key = .rsa pk) :
    ∃ C : Certificate, octets der = (certV C).encode ∧
      C.tbs.spki.alg = ⟨rsaArcs, some nullV⟩ ∧ C.tbs.spki.key.bytes = (rsaPubV pk.n pk.e).encode ∧
      2 ^ 1023 ≤ pk.n ∧ pk.n < 2 ^ 8192 ∧ 3 ≤ pk.e ∧ pk.e < 2 ^ 32 ∧ pk.e % 2 = 1 := by
  obtain ⟨C, _, _, h3, ht⟩ := parse_wf h
  have hs := (toCert_ok ht).2.1
  rw [hk] at hs
  obtain ⟨a, -, b, k⟩ := spkiKey_rsa hs
  simp only [rsaKeyOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at k
  exact ⟨C, h3, a, b, k.1.1.1.1, k.1.1.1.2, k.1.1.2, k.1.2, k.2⟩

/-- **EC keys of accepted certificates** are valid P-256/P-384 points (SEC1 §2.3.4). -/
theorem parse_ec_key {der : ByteArray} {c : Cert} {cv : String} {pt : ByteArray}
    (h : parse der = .ok c) (hk : c.key = .ec cv pt) :
    ∃ C : Certificate, octets der = (certV C).encode ∧ EcKeyOk C.tbs.spki cv pt := by
  obtain ⟨C, _, _, h3, ht⟩ := parse_wf h
  have hs := (toCert_ok ht).2.1
  rw [hk] at hs
  exact ⟨C, h3, spkiKey_ec hs⟩

/-- **Verification cost of an accepted RSA key**: `RSA.powMod` with its exponent runs
    `Nat.log2 e + 1 ≤ 32` square-and-multiply steps, every operand below the modulus `< 2^8192`. -/
theorem rsaKeyOk_cost {n e : Nat} (h : rsaKeyOk n e = true) : Nat.log2 e + 1 ≤ 32 ∧ n < 2 ^ 8192 := by
  simp only [rsaKeyOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  refine ⟨?_, h.1.1.1.2⟩
  have : Nat.log2 e < 32 := (Nat.log2_lt (by omega)).2 h.1.2
  omega

/-- **Every key path building verifies with, from the server's chain, is bounded**: an RSA key
    of a pool certificate has a modulus below `2^8192` and an exponent below `2^32` (so each of
    the at most `(maxPool+1)·(maxPool+R)` signature checks, `validate_sigChecks`, is bounded). -/
theorem poolOf_keys {chain : List ByteArray} {x : Cert} {pk : RSA.PublicKey} (hx : x ∈ poolOf chain)
    (hk : x.key = .rsa pk) : Nat.log2 pk.e + 1 ≤ 32 ∧ pk.n < 2 ^ 8192 := by
  obtain ⟨d, -, hd⟩ := mem_poolOf hx
  obtain ⟨C, _, _, _, ht⟩ := parse_wf hd
  have hs := (toCert_ok ht).2.1
  rw [hk] at hs
  exact rsaKeyOk_cost (spkiKey_rsa hs).2.2.2

/-! ## algorithms -/

theorem unsupported_ne (x s : String) (hs : s.toList.head? = some '1') : "unsupported:" ++ x ≠ s := by
  intro h
  have := congrArg (fun t : String => t.toList.head?) h
  simp only [String.toList_append] at this
  rw [hs] at this
  simp at this

/-- **Only the seven signature algorithms of `sigAlgNames` are ever accepted** (RSA PKCS#1 v1.5
    and ECDSA with SHA-256/384/512, RSASSA-PSS); in particular nothing with MD5 or SHA-1. -/
theorem verifyWith_alg {k : PubKey} {a : String} {p : Option (RSA.Hash × Nat)} {m s : ByteArray}
    (h : verifyWith k a p m s = true) : a ∈ sigAlgNames.map (·.2) := by
  unfold verifyWith at h
  split at h
  · rename_i ha; simp only [beq_iff_eq] at ha; subst ha; simp [sigAlgNames, OID_RSA_PSS]
  · simp only [sigAlgNames, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
    split at h
    · rename_i heq
      unfold rsaSigHash at heq
      split at heq <;> simp_all
    · rename_i heq
      unfold ecSigHash at heq
      split at heq <;> simp_all
    · simp at h

theorem lookup_some_mem {α β : Type} [BEq α] [LawfulBEq α] :
    ∀ (l : List (α × β)) (a : α) (b : β), l.lookup a = some b → a ∈ l.map (·.1)
  | [], _, _, h => by simp [List.lookup] at h
  | (k, v) :: t, a, b, h => by
    simp only [List.lookup] at h
    split at h
    · rename_i hk; simp only [beq_iff_eq] at hk; simp [hk]
    · exact List.mem_cons_of_mem _ (lookup_some_mem t a b h)

theorem algName_mem {o : List Nat} (h : algName o ∈ sigAlgNames.map (·.2)) :
    o ∈ sigAlgNames.map (·.1) := by
  unfold algName at h
  split at h
  · rename_i s hs; exact lookup_some_mem _ _ _ hs
  · exfalso
    simp only [sigAlgNames, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at h
    rcases h with h | h | h | h | h | h | h <;> exact unsupported_ne _ _ (by decide) h

/-- **A certificate signature is accepted only for an algorithm of `sigAlgNames`** (by OID: RSA
    PKCS#1 v1.5 with SHA-256/384/512, RSASSA-PSS, ECDSA with SHA-256/384/512). MD5
    (`1.2.840.113549.1.1.4`), SHA-1 (`…1.1.5`, `1.2.840.10045.4.1`) and every other algorithm
    are refused, so a chain that needs one is rejected (RFC 8446 §4.4.2.4). -/
theorem parse_signedBy_alg {der : ByteArray} {c : Cert} {k : PubKey} (h : parse der = .ok c)
    (hs : signedBy c k = true) :
    ∃ C : Certificate, octets der = (certV C).encode ∧ C.sigAlg.oid ∈ sigAlgNames.map (·.1) := by
  obtain ⟨C, _, _, h3, ht⟩ := parse_wf h
  have ha := verifyWith_alg hs
  rw [(toCert_ok ht).2.2.2.2.1] at ha
  exact ⟨C, h3, algName_mem ha⟩

/-- What the mandatory certificate algorithms (RFC 8446 §9.1) are checked with:
    sha256WithRSAEncryption is RSASSA-PKCS1-v1_5 with SHA-256, id-RSASSA-PSS with SHA-256
    parameters is RSASSA-PSS with SHA-256 and salt length 32, ecdsa-with-SHA256 on a P-256 key is
    ECDSA P-256 with SHA-256. -/
theorem verifyWith_table (pk : RSA.PublicKey) (pt : ByteArray) (p : Option (RSA.Hash × Nat))
    (m s : ByteArray) :
    verifyWith (.rsa pk) "1.2.840.113549.1.1.11" p m s = RSA.verifyPkcs1 pk .sha256 m s ∧
    verifyWith (.rsa pk) OID_RSA_PSS (some (.sha256, 32)) m s = RSA.verifyPssSalt pk .sha256 32 m s ∧
    verifyWith (.ec OID_P256 pt) "1.2.840.10045.4.3.2" p m s = EC.verifyDer EC.P256 pt .sha256 m s :=
  ⟨rfl, rfl, rfl⟩

theorem md5_sha1_refused :
    [1, 2, 840, 113549, 1, 1, 4] ∉ sigAlgNames.map (·.1) ∧
    [1, 2, 840, 113549, 1, 1, 5] ∉ sigAlgNames.map (·.1) ∧
    [1, 2, 840, 10045, 4, 1] ∉ sigAlgNames.map (·.1) ∧
    [1, 2, 840, 10040, 4, 3] ∉ sigAlgNames.map (·.1) := by decide

/-- **RSASSA-PSS certificate signatures have salt length = hash length** (RFC 8446 §4.2.3). -/
theorem decPss_salt {v : Value} {h : RSA.Hash} {n : Nat} (hd : decPss v = some (h, n)) :
    n = h.len := by
  unfold decPss at hd
  split at hd
  · split at hd
    · split at hd
      · rename_i hc
        simp only [Option.some.injEq, Prod.mk.injEq] at hd
        obtain ⟨rfl, rfl⟩ := hd
        exact hc.2.2
      · cases hd
    · cases hd
  · cases hd

theorem parse_pss_salt {der : ByteArray} {c : Cert} {h : RSA.Hash} {n : Nat}
    (hp : parse der = .ok c) (hc : c.sigAlg = OID_RSA_PSS) (hpss : c.pss = some (h, n)) :
    n = h.len := by
  obtain ⟨C, _, _, _, ht⟩ := parse_wf hp
  obtain ⟨p, hb, hp'⟩ := (toCert_ok ht).2.2.2.2.2.2.1 hc
  rw [hpss] at hp'; cases hp'
  cases hq : C.sigAlg.params with
  | none => rw [hq] at hb; cases hb
  | some v => rw [hq] at hb; exact decPss_salt hb

/-! ## version -/

/-- **A certificate with subjectAltName entries is X.509 v3** (`version = 2`), as the leaf of
    every accepted chain is (`nameOk` needs a dNSName or iPAddress entry; RFC 8446 §4.4.2.2). -/
theorem parse_v3_of_names {der : ByteArray} {c : Cert} (h : parse der = .ok c)
    (hn : c.dnsNames ≠ [] ∨ c.ipAddrs ≠ []) :
    ∃ C : Certificate, octets der = (certV C).encode ∧ C.tbs.version = 2 := by
  obtain ⟨C, h1, _, h3, ht⟩ := parse_wf h
  refine ⟨C, h3, ?_⟩
  cases he : C.tbs.exts with
  | some es => exact (h1.1.2.2.2.2.2.2.2.2.2.2 es he).1
  | none =>
    have := (toCert_ok ht).2.2.2.2.2.2.2.2 he
    rcases hn with hn | hn
    · exact absurd this.1 hn
    · exact absurd this.2 hn

end LeanTLS.X509
