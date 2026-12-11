import LeanTLS.EC
import LeanTLS.IP
/-!
# X.509 certificates (RFC 5280): parsing, signatures, hostname matching, path validation

Everything here is pure; `LeanTLS.TrustStore` loads roots from disk and `LeanTLS.Client`
calls `validate` with the current time.

Policy (deliberately conservative):
* signatures: RSA PKCS#1 v1.5 with SHA-256/384/512, RSASSA-PSS (RFC 4055 parameters: SHA-256/
  384/512, MGF1 with the same hash, any salt length, trailer 1; keys with the rsaEncryption OID),
  ECDSA P-256/P-384 with SHA-256/384/512;
* every certificate in the path must be inside its validity period (a trust anchor's own dates
  are not checked);
* every issuing certificate in the path must assert `basicConstraints cA=TRUE`, have
  `keyCertSign` if `keyUsage` is present, and, if it has a `pathLenConstraint` `n`, have at most
  `n` intermediate certificates below it (RFC 5280 §4.2.1.9; self-issued intermediates are
  counted too, which is stricter than the RFC);
* an unknown **critical** extension rejects the certificate; LeanTLS acts on basicConstraints,
  keyUsage, subjectAltName and extendedKeyUsage only (`handledExts`), so a critical name
  constraints extension rejects the CA that carries it (`parseExts_unknownCritical`);
* the leaf must name the host in `subjectAltName` (CN is ignored, as browsers do): an IP address
  host only by an iPAddress entry with the same bytes, a DNS host only by a dNSName entry
  (`nameOk`); if it has `extendedKeyUsage`, it must include `serverAuth`; if it has `keyUsage`, it
  must include `digitalSignature` (its key signs the CertificateVerify);
* at most `maxPool` (8) certificates after the leaf are looked at, and the path search does at
  most `(n+1)·(n+R)` signature checks for `n` of them and `R` roots;
* revocation (CRL/OCSP) and certificate policies are not checked; name constraints are not
  supported (they are critical, so such a CA is rejected).

What is proved (in `LeanTLS.Spec.X509Props`, kernel-checked, no `native_decide`):
* `validate_sound`: every chain `validate` accepts is a `ValidPath` (the conditions above, the
  top certificate signed by a trusted root's key), with `pathLen_at` giving the depth rule;
* `hostMatches_iff`: the exact hostname rule; `validate_sigChecks`: the work bound.
Signature verification itself (`signedBy`) is trusted here, not proved.
-/
namespace LeanTLS.X509
open ASN1

inductive PubKey where
  | rsa (pk : RSA.PublicKey)
  | ec (curve : String) (point : ByteArray)

instance : Inhabited PubKey := ⟨.rsa ⟨0, 0⟩⟩

structure Cert where
  der : ByteArray
  tbs : ByteArray
  sigAlg : String
  signature : ByteArray
  issuer : ByteArray
  subject : ByteArray
  notBefore : Int
  notAfter : Int
  key : PubKey
  isCA : Bool := false
  pathLen : Option Nat := none
  keyUsage : Option Nat := none        -- first two bytes of the KeyUsage BIT STRING, big-endian
  dnsNames : List String := []
  ipAddrs : List ByteArray := []        -- iPAddress SAN entries (4 or 16 bytes)
  pss : Option (RSA.Hash × Nat) := none -- RSASSA-PSS signature parameters (hash, salt length)
  ekuServerAuth : Option Bool := none  -- `none` = no EKU extension
  unknownCritical : List String := []
  deriving Inhabited

def OID_RSA := "1.2.840.113549.1.1.1"
def OID_EC := "1.2.840.10045.2.1"
def OID_P256 := "1.2.840.10045.3.1.7"
def OID_P384 := "1.3.132.0.34"
def OID_RSA_PSS := "1.2.840.113549.1.1.10"
def OID_MGF1 := "1.2.840.113549.1.1.8"

/-- The hash algorithms RSASSA-PSS parameters may name (SHA-1 and SHA-224 are refused). -/
def hashOfOid : String → Option RSA.Hash
  | "2.16.840.1.101.3.4.2.1" => some .sha256
  | "2.16.840.1.101.3.4.2.2" => some .sha384
  | "2.16.840.1.101.3.4.2.3" => some .sha512
  | _ => none

/-- The OID of an AlgorithmIdentifier. -/
def algOid (b : ByteArray) (alg : TLV) : String :=
  match (children b alg)[0]? with
  | some o => if o.tag == TAG_OID then oidString b o else ""
  | none => ""

/-- RSASSA-PSS-params (RFC 4055 §3.1) of a signature AlgorithmIdentifier `alg`:
    `SEQUENCE { [0] hashAlgorithm, [1] maskGenAlgorithm, [2] saltLength DEFAULT 20,
    [3] trailerField DEFAULT 1 }`, fields in this order, each at most once. The hash must be
    SHA-256/384/512 (so `[0]` must be present: its default is SHA-1), the mask generation
    MGF1 with the same hash, the trailer 1. Returns (hash, salt length). -/
def parsePssParams (b : ByteArray) (alg : TLV) : Option (RSA.Hash × Nat) :=
  match children b alg with
  | [_, params] =>
    if params.tag != TAG_SEQUENCE then none else
    let fs := children b params
    let tags := fs.map (·.tag)
    let ordered := (tags.zip tags.tail).all (fun (x, y) => x < y) &&
      tags.all (fun t => 0xa0 ≤ t && t ≤ 0xa3)
    if !ordered then none else
    let field (t : Nat) : Option TLV := (fs.find? (·.tag == t)).bind fun f => (children b f)[0]?
    match field 0xa0, field 0xa1 with
    | some hAlg, some mAlg =>
      let hOid := algOid b hAlg
      match hashOfOid hOid with
      | none => none
      | some h =>
        let mgfOk := algOid b mAlg == OID_MGF1 &&
          (match (children b mAlg)[1]? with
           | some p => algOid b p == hOid
           | none => false)
        let salt := match field 0xa2 with
          | some t => if t.tag == TAG_INTEGER then some (natOf b t) else none
          | none => some 20
        let trailerOk := match field 0xa3 with
          | some t => t.tag == TAG_INTEGER && natOf b t == 1
          | none => true
        match salt with
        | some sl => if mgfOk && trailerOk then some (h, sl) else none
        | none => none
    | _, _ => none
  | _ => none

def child? (l : List TLV) (i : Nat) : Except String TLV :=
  match l[i]? with
  | some t => .ok t
  | none => .error "truncated certificate"

def parseKey (b : ByteArray) (spki : TLV) : Except String PubKey := do
  let parts := children b spki
  let alg ← child? parts 0
  let bitsT ← child? parts 1
  let algParts := children b alg
  let oid ← child? algParts 0
  let keyBits := bits b bitsT
  match oidString b oid with
  | "1.2.840.113549.1.1.1" =>
    let some seq := tlv keyBits 0 | throw "bad RSA key"
    match children keyBits seq with
    | [n, e] => return .rsa ⟨natOf keyBits n, natOf keyBits e⟩
    | _ => throw "bad RSA key"
  | "1.2.840.10045.2.1" =>
    let curve ← child? algParts 1
    return .ec (oidString b curve) keyBits
  | o => throw s!"unsupported public key algorithm {o}"

/-- The extensions LeanTLS acts on: basicConstraints, keyUsage, subjectAltName,
    extendedKeyUsage. Every other extension marked critical rejects the certificate. -/
def handledExts : List String := ["2.5.29.19", "2.5.29.15", "2.5.29.17", "2.5.29.37"]

/-- basicConstraints `cA`: the first field is a BOOLEAN and its value is not FALSE (an absent
    `cA` means FALSE, RFC 5280 §4.2.1.9). -/
def bcCA (v : ByteArray) (fs : List TLV) : Bool :=
  match fs[0]? with
  | some t => t.tag == TAG_BOOLEAN && rd8 v t.start != 0
  | none => false

theorem bcCA_iff (v : ByteArray) (fs : List TLV) :
    bcCA v fs = true ↔ ∃ t, fs[0]? = some t ∧ t.tag = TAG_BOOLEAN ∧ rd8 v t.start ≠ 0 := by
  unfold bcCA
  split <;> simp_all

/-- Apply the value `v` (its outer element `inner`) of a handled extension `oid`. -/
def applyExt (oid : String) (v : ByteArray) (inner : TLV) (c : Cert) : Cert :=
  match oid with
  | "2.5.29.19" =>   -- basicConstraints
    let fs := children v inner
    let pl := (fs.find? (·.tag == TAG_INTEGER)).map (natOf v)
    { c with isCA := bcCA v fs, pathLen := pl }
  | "2.5.29.15" =>   -- keyUsage
    { c with keyUsage := some (rd8 v (inner.start + 1) * 256 + rd8 v (inner.start + 2)) }
  | "2.5.29.17" =>   -- subjectAltName: dNSName [2], iPAddress [7]
    let gs := children v inner
    let names := gs.filterMap fun g =>
      if g.tag == 0x82 then some (String.ofList ((content v g).toList.map (fun x => Char.ofNat x.toNat)))
      else none
    let ips := gs.filterMap fun g => if g.tag == 0x87 then some (content v g) else none
    { c with dnsNames := names, ipAddrs := ips }
  | "2.5.29.37" =>   -- extendedKeyUsage
    let oids := (children v inner).map (oidString v)
    { c with ekuServerAuth := some (oids.contains "1.3.6.1.5.5.7.3.1" || oids.contains "2.5.29.37.0") }
  | _ => c

theorem applyExt_unknownCritical (oid : String) (v : ByteArray) (inner : TLV) (c : Cert) :
    (applyExt oid v inner c).unknownCritical = c.unknownCritical := by
  unfold applyExt; split <;> rfl

/-- Is extension `e` (a SEQUENCE `{extnID, critical BOOLEAN DEFAULT FALSE, extnValue}`) critical? -/
def extCritical (b : ByteArray) (parts : List TLV) : Bool :=
  match parts[1]? with
  | some t => t.tag == TAG_BOOLEAN && rd8 b t.start != 0
  | none => false

/-- Remember extension `oid` if it is critical and not handled. -/
def markCritical (b : ByteArray) (parts : List TLV) (oid : String) (c : Cert) : Cert :=
  if extCritical b parts && !handledExts.contains oid then
    { c with unknownCritical := oid :: c.unknownCritical } else c

/-- Apply the value (the last part, an OCTET STRING) of extension `oid`. -/
def applyVal (b : ByteArray) (parts : List TLV) (oid : String) (c : Cert) : Cert :=
  match parts.getLast? with
  | none => c
  | some valT =>
    match tlv (content b valT) 0 with
    | none => c
    | some inner => applyExt oid (content b valT) inner c

/-- One extension: remember it if it is critical and not handled, then apply it. -/
def extStep (b : ByteArray) (c : Cert) (e : TLV) : Cert :=
  match (children b e)[0]? with
  | none => c
  | some oidT =>
    applyVal b (children b e) (oidString b oidT) (markCritical b (children b e) (oidString b oidT) c)

/-- Parse the extensions we act on; remember unknown critical ones. -/
def parseExts (b : ByteArray) (exts : TLV) (c : Cert) : Cert :=
  (children b exts).foldl (extStep b) c

theorem applyVal_unknownCritical (b : ByteArray) (parts : List TLV) (oid : String) (c : Cert) :
    (applyVal b parts oid c).unknownCritical = c.unknownCritical := by
  unfold applyVal
  split
  · rfl
  · split
    · rfl
    · exact applyExt_unknownCritical _ _ _ _

theorem markCritical_mono (b : ByteArray) (parts : List TLV) (oid o : String) (c : Cert)
    (h : o ∈ c.unknownCritical) : o ∈ (markCritical b parts oid c).unknownCritical := by
  unfold markCritical
  split
  · exact List.mem_cons_of_mem _ h
  · exact h

theorem extStep_mono (b : ByteArray) (c : Cert) (e : TLV) (o : String)
    (h : o ∈ c.unknownCritical) : o ∈ (extStep b c e).unknownCritical := by
  unfold extStep
  split
  · exact h
  · rw [applyVal_unknownCritical]; exact markCritical_mono _ _ _ _ _ h

theorem foldl_extStep_mono (b : ByteArray) : ∀ (es : List TLV) (c : Cert) (o : String),
    o ∈ c.unknownCritical → o ∈ (es.foldl (extStep b) c).unknownCritical
  | [], _, _, h => h
  | e :: es, c, o, h => foldl_extStep_mono b es _ o (extStep_mono b c e o h)

/-- **Unknown critical extensions are remembered (RFC 5280 §4.2).** "A certificate-using system
MUST reject the certificate if it encounters a critical extension it does not recognize". Every
extension of the certificate whose OID is not one of the four handled ones
(basicConstraints, keyUsage, subjectAltName, extendedKeyUsage) and that is marked critical ends
up in `unknownCritical`, which `validate` requires to be empty for the leaf and every issuer
(`validate_sound`). So, e.g., a critical nameConstraints (2.5.29.30) rejects its CA. -/
theorem parseExts_unknownCritical (b : ByteArray) (exts : TLV) (c : Cert) (e oidT : TLV)
    (he : e ∈ children b exts) (ho : (children b e)[0]? = some oidT)
    (hc : extCritical b (children b e) = true)
    (hn : oidString b oidT ∉ ["2.5.29.19", "2.5.29.15", "2.5.29.17", "2.5.29.37"]) :
    oidString b oidT ∈ (parseExts b exts c).unknownCritical := by
  unfold parseExts
  obtain ⟨l1, l2, hsplit⟩ := List.append_of_mem he
  rw [hsplit, List.foldl_append, List.foldl_cons]
  apply foldl_extStep_mono
  have hnc : handledExts.contains (oidString b oidT) = false := by
    simp only [handledExts] at hn ⊢
    simpa using hn
  simp only [extStep, ho]
  rw [applyVal_unknownCritical]
  unfold markCritical
  rw [hc, hnc]
  simp only [Bool.not_false, Bool.and_self, ↓reduceIte]
  exact List.mem_cons_self

def parse (der : ByteArray) : Except String Cert := do
  let some top := tlv der 0 | throw "not DER"
  let parts := children der top
  let tbsT ← child? parts 0
  let sigAlgT ← child? parts 1
  let sigT ← child? parts 2
  let tbsParts := children der tbsT
  let off := if (tbsParts[0]?.map (·.tag)) == some 0xa0 then 1 else 0
  let issuerT ← child? tbsParts (off + 2)
  let validityT ← child? tbsParts (off + 3)
  let subjectT ← child? tbsParts (off + 4)
  let spkiT ← child? tbsParts (off + 5)
  let times := children der validityT
  let some nb := (times[0]?).bind (timeOf der) | throw "bad notBefore"
  let some na := (times[1]?).bind (timeOf der) | throw "bad notAfter"
  let sigOid ← child? (children der sigAlgT) 0
  let key ← parseKey der spkiT
  let sigAlg := oidString der sigOid
  let pss ← if sigAlg == OID_RSA_PSS then
      match parsePssParams der sigAlgT with
      | some p => pure (some p)
      | none => throw "bad or unsupported RSASSA-PSS parameters"
    else pure none
  let c : Cert := {
    der, tbs := whole der tbsT, sigAlg, signature := bits der sigT,
    issuer := whole der issuerT, subject := whole der subjectT,
    notBefore := nb, notAfter := na, key, pss }
  match tbsParts.find? (·.tag == 0xa3) with
  | some wrap =>
    match children der wrap with
    | [exts] => return parseExts der exts c
    | _ => return c
  | none => return c

/-! ## signatures -/

def curveOf : String → Option EC.Curve
  | "1.2.840.10045.3.1.7" => some EC.P256
  | "1.3.132.0.34" => some EC.P384
  | _ => none

/-- Verify `sig` over `msg` with `key` for an X.509 signature algorithm OID; `pss` are the
    RSASSA-PSS parameters (hash, salt length) when `sigAlg` is id-RSASSA-PSS. -/
def verifyWith (key : PubKey) (sigAlg : String) (pss : Option (RSA.Hash × Nat)) (msg sig : ByteArray) :
    Bool :=
  if sigAlg == OID_RSA_PSS then
    match key, pss with
    | .rsa pk, some (h, sLen) => RSA.verifyPssSalt pk h sLen msg sig
    | _, _ => false
  else
  let rsaHash : Option RSA.Hash := match sigAlg with
    | "1.2.840.113549.1.1.11" => some .sha256
    | "1.2.840.113549.1.1.12" => some .sha384
    | "1.2.840.113549.1.1.13" => some .sha512
    | _ => none
  let ecHash : Option RSA.Hash := match sigAlg with
    | "1.2.840.10045.4.3.2" => some .sha256
    | "1.2.840.10045.4.3.3" => some .sha384
    | "1.2.840.10045.4.3.4" => some .sha512
    | _ => none
  match key, rsaHash, ecHash with
  | .rsa pk, some h, _ => RSA.verifyPkcs1 pk h msg sig
  | .ec curve pt, _, some h =>
    match curveOf curve with
    | some c => EC.verifyDer c pt h msg sig
    | none => false
  | _, _, _ => false

/-- `child` was signed by the holder of `issuerKey`. -/
def signedBy (child : Cert) (issuerKey : PubKey) : Bool :=
  verifyWith issuerKey child.sigAlg child.pss child.tbs child.signature

/-! ## hostname matching (RFC 6125 §6.4) -/

def lowerAscii (s : String) : String := s.map Char.toLower

/-- A name compared for matching: ASCII-lowercased, one trailing `.` removed. -/
def normName (s : String) : List Char :=
  let cs := s.toList.map Char.toLower
  if cs.getLast? = some '.' then cs.dropLast else cs

/-- The labels of a name: `normName` split at every `.`. -/
def labels (s : String) : List String := ((normName s).splitOn '.').map String.ofList

/-- Labels without wildcard: no `*` label, no empty label, and equal. -/
def plainMatch (ps hs : List String) : Bool := !ps.contains "*" && !ps.contains "" && ps == hs

/-- Match reference labels against a presented identifier's labels. A wildcard is allowed only
    as the complete left-most label, with at least two non-empty, non-wildcard labels after it;
    it stands for exactly one non-empty host label and the remaining labels must be equal. -/
def matchLabels : List String → List String → Bool
  | p :: rest, hs =>
    if p = "*" then
      match hs with
      | h :: hrest => h != "" && 2 ≤ rest.length && !rest.contains "*" && !rest.contains "" &&
          rest == hrest
      | [] => false
    else plainMatch (p :: rest) hs
  | [], hs => plainMatch [] hs

/-- A wildcard covers exactly one label (see `matchLabels_wild_suffix` for which one). -/
theorem matchLabels_wild_one (ps hs : List String) (h : matchLabels ("*" :: ps) hs = true) :
    hs.length = ps.length + 1 := by
  cases hs with
  | nil => simp [matchLabels] at h
  | cons x xs =>
    simp only [matchLabels, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h
    simp [h.2]

/-- **A wildcard is one non-empty label and the rest must be the pattern's labels.** -/
theorem matchLabels_wild_suffix (ps hs : List String) (h : matchLabels ("*" :: ps) hs = true) :
    ∃ x, x ≠ "" ∧ hs = x :: ps := by
  cases hs with
  | nil => simp [matchLabels] at h
  | cons x xs =>
    simp only [matchLabels, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
    exact ⟨x, h.1.1.1.1, by rw [h.2]⟩

/-- **A wildcard never matches the bare parent domain** (`*.example.com` ≠ `example.com`). -/
theorem matchLabels_wild_not_parent (ps : List String) : matchLabels ("*" :: ps) ps = false := by
  cases h : matchLabels ("*" :: ps) ps
  · rfl
  · have := matchLabels_wild_one ps ps h; omega

/-- **No wildcard on public suffixes**: `*.com` matches nothing. -/
theorem matchLabels_wild_tld (tld : String) (hs : List String) :
    matchLabels ["*", tld] hs = false := by
  cases hs with
  | nil => rfl
  | cons x xs => simp [matchLabels]

def hostMatches (pattern host : String) : Bool := matchLabels (labels pattern) (labels host)

/-! ## path validation (RFC 5280 §6.1, as implemented)

The server's certificates after the leaf (at most `maxPool` of them) form the *pool*. Nodes are
indices into `leaf :: pool` (0 = leaf). All signature checks are done up front, once per
(child, issuer) pair, into `edgeMatrix` and `rootRow`; `search` then only reads Booleans: a
breadth-first search from the leaf that visits every certificate at most once, so a server
cannot make the client loop or search exponentially many paths. Breadth-first order reaches
every certificate at its smallest depth, which is the one most likely to satisfy
`pathLenConstraint`. -/

def KU_DIGITAL_SIGNATURE : Nat := 0x8000
def KU_KEY_CERT_SIGN : Nat := 0x0400

def timeOk (c : Cert) (now : Int) : Bool := c.notBefore ≤ now && now ≤ c.notAfter

/-- Depth-independent checks on an issuing certificate: inside its validity period, no unknown
    critical extension, `cA=TRUE`, and `keyCertSign` if it has a `keyUsage` extension. -/
def issuerOk (now : Int) (i : Cert) : Bool :=
  timeOk i now && i.unknownCritical.isEmpty && i.isCA &&
    i.keyUsage.all (fun ku => ku &&& KU_KEY_CERT_SIGN != 0)

/-- RFC 5280 §4.2.1.9: a CA with `pathLenConstraint` `pl` may have at most `pl` intermediate
    certificates below it in the path; `depth` is that number. -/
def pathLenOk (pathLen : Option Nat) (depth : Nat) : Bool := pathLen.all (depth ≤ ·)

/-- `i` may have issued `c`: names chain, `i` passes `issuerOk`, and `c`'s signature verifies
    under `i`'s key (checked last, so at most one signature check). -/
def issues (now : Int) (i c : Cert) : Bool :=
  i.subject == c.issuer && issuerOk now i && signedBy c i.key

/-- The most certificates after the leaf that are considered; later ones are ignored. -/
def maxPool : Nat := 8

/-- The certificates after the leaf that path building may use. -/
def poolOf (chain : List ByteArray) : List Cert :=
  ((chain.drop 1).take maxPool).filterMap fun d => (parse d).toOption

/-- Row `c` (for `(leaf :: pool)[c]`), column `j` (for `pool[j]`): `pool[j]` issued it. -/
def edgeMatrix (now : Int) (leaf : Cert) (pool : List Cert) : List (List Bool) :=
  (leaf :: pool).map fun c => pool.map fun i => issues now i c

/-- Which trusted roots signed `c` (subject = `c`'s issuer and the signature verifies). -/
def rootRow (roots : List Cert) (c : Cert) : List Bool :=
  roots.map fun r => r.subject == c.issuer && signedBy c r.key

/-- `c` is a trusted root itself, or is signed by one. -/
def anchored (roots : List Cert) (c : Cert) : Bool :=
  roots.any (fun r => r.der == c.der) || (rootRow roots c).any id

/-- Breadth-first search over node indices. `frontier` holds the nodes first reached at
    `depth` (the number of intermediates from the leaf up to and including them), `seen` every
    node reached so far. Takes only Booleans: no signature checks happen here. -/
def search (pathLens : List (Option Nat)) (edges : List (List Bool)) (anchors : List Bool) :
    Nat → List Nat → List Nat → Nat → Bool
  | 0, _, _, _ => false
  | fuel + 1, frontier, seen, depth =>
    frontier.any (fun c => anchors.getD c false) ||
      let next := (List.range pathLens.length).filterMap fun j =>
        if !seen.contains (j + 1) && pathLenOk (pathLens.getD j none) depth &&
            frontier.any (fun c => (edges.getD c []).getD j false) then some (j + 1) else none
      !next.isEmpty && search pathLens edges anchors fuel next (seen ++ next) (depth + 1)

/-- A path from `leaf` through `pool` to a trust anchor exists. -/
def chainOk (roots pool : List Cert) (now : Int) (leaf : Cert) : Bool :=
  search (pool.map (·.pathLen)) (edgeMatrix now leaf pool) ((leaf :: pool).map (anchored roots))
    (pool.length + 1) [0] [0] 0

/-- The leaf names `host` (RFC 6125 §6.4, RFC 5280 §4.2.1.6): an IP address host (`IP.hostIP`)
    only by an iPAddress entry with the same bytes; any other host only if it is not an IP
    literal at all, by a dNSName entry (`hostMatches`). -/
def nameOk (leaf : Cert) (host : String) : Bool :=
  match IP.hostIP host with
  | some ip => leaf.ipAddrs.contains ip
  | none => !IP.isIPLiteral host && leaf.dnsNames.any (hostMatches · host)

/-- **An IP address host is matched only against iPAddress entries** (RFC 6125 §6.2.1,
    RFC 5280 §4.2.1.6), byte for byte; dNSName entries play no part. -/
theorem nameOk_ip (leaf : Cert) (host : String) (ip : ByteArray) (h : IP.hostIP host = some ip) :
    nameOk leaf host = true ↔ ip ∈ leaf.ipAddrs := by
  simp [nameOk, h]

/-- **A host that is not an IP literal is matched only against dNSName entries.** -/
theorem nameOk_dns (leaf : Cert) (host : String) (h : IP.isIPLiteral host = false) :
    nameOk leaf host = leaf.dnsNames.any (hostMatches · host) := by
  simp [nameOk, IP.hostIP_none_of_not_literal h, h]

/-- What the leaf itself must satisfy, or why it is refused. -/
def leafProblem (leaf : Cert) (host : String) (now : Int) : Option String :=
  if !timeOk leaf now then some "certificate expired or not yet valid"
  else if !leaf.unknownCritical.isEmpty then
    some s!"unsupported critical extension {leaf.unknownCritical}"
  else if !nameOk leaf host then
    some s!"certificate is not valid for {host} (names: {leaf.dnsNames.take 6})"
  else if !leaf.ekuServerAuth.getD true then some "certificate not valid for TLS server authentication"
  else if !leaf.keyUsage.all (fun ku => ku &&& KU_DIGITAL_SIGNATURE != 0) then
    some "certificate key usage does not allow digitalSignature"
  else none

theorem leafProblem_none (leaf : Cert) (host : String) (now : Int)
    (h : leafProblem leaf host now = none) :
    timeOk leaf now = true ∧ leaf.unknownCritical.isEmpty = true ∧ nameOk leaf host = true ∧
      leaf.ekuServerAuth.getD true = true ∧
      leaf.keyUsage.all (fun ku => ku &&& KU_DIGITAL_SIGNATURE != 0) = true := by
  unfold leafProblem at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  rename_i h3
  split at h; · cases h
  rename_i h4
  split at h; · cases h
  rename_i h5
  simp only [Bool.not_eq_true', Bool.not_eq_false] at h1 h2 h3 h4 h5
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4,
    by simpa using h5⟩

/-- Validate the server's chain (`chain[0]` = leaf) for `host` at Unix time `now`.
    Returns the leaf certificate. -/
def validate (roots : List Cert) (chain : List ByteArray) (host : String) (now : Int) :
    Except String Cert :=
  match chain.head? with
  | none => .error "server sent no certificate"
  | some leafDer =>
    match parse leafDer with
    | .error e => .error e
    | .ok leaf =>
      match leafProblem leaf host now with
      | some e => .error e
      | none =>
        if chainOk roots (poolOf chain) now leaf then .ok leaf
        else .error "no trusted path to a root certificate"

/-! ## TLS 1.3 CertificateVerify (RFC 8446 §4.4.3) -/

/-- The signed content: 64 spaces, context string, a zero byte, then the transcript hash. -/
def certVerifyContent (transcriptHash : ByteArray) : ByteArray :=
  mapBytes (fun _ => 0x20) (zeros 64) ++ ofString "TLS 1.3, server CertificateVerify" ++ u8 0 ++
    transcriptHash

/-- Verify a CertificateVerify signature with the leaf key. PKCS#1 v1.5 schemes are not allowed
    in TLS 1.3 CertificateVerify and are rejected. -/
def verifyCertificateVerify (key : PubKey) (scheme : Nat) (sig transcriptHash : ByteArray) : Bool :=
  let msg := certVerifyContent transcriptHash
  match scheme, key with
  | 0x0403, .ec curve pt => curve == OID_P256 && EC.verifyDer EC.P256 pt .sha256 msg sig
  | 0x0503, .ec curve pt => curve == OID_P384 && EC.verifyDer EC.P384 pt .sha384 msg sig
  | 0x0804, .rsa pk => RSA.verifyPss pk .sha256 msg sig
  | 0x0805, .rsa pk => RSA.verifyPss pk .sha384 msg sig
  | 0x0806, .rsa pk => RSA.verifyPss pk .sha512 msg sig
  | _, _ => false

/-! ## PEM -/

def b64val (c : UInt8) : Option Nat :=
  if 65 ≤ c ∧ c ≤ 90 then some (c.toNat - 65)
  else if 97 ≤ c ∧ c ≤ 122 then some (c.toNat - 71)
  else if 48 ≤ c ∧ c ≤ 57 then some (c.toNat + 4)
  else if c == 43 then some 62 else if c == 47 then some 63 else none

/-- Base64 decode (whitespace ignored, stops at `=`). -/
def base64Decode (s : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut acc := 0
  let mut nbits := 0
  for c in s.toList do
    if c == 61 then break
    match b64val c with
    | some v =>
      acc := (acc * 64 + v) % 2 ^ 24
      nbits := nbits + 6
      if nbits ≥ 8 then
        nbits := nbits - 8
        out := out.push ((acc / 2 ^ nbits) % 256).toUInt8
    | none => pure ()
  return out

/-- All `CERTIFICATE` blocks of a PEM bundle, DER-decoded. -/
def pemCerts (pem : String) : List ByteArray :=
  ((pem.splitOn "-----BEGIN CERTIFICATE-----").drop 1).filterMap fun blk =>
    match blk.splitOn "-----END CERTIFICATE-----" with
    | body :: _ => some (base64Decode body.toUTF8)
    | [] => none

end LeanTLS.X509
