import LeanTLS.EC
import LeanTLS.ECP521
import LeanTLS.IP
import LeanTLS.Der.X509Decode
import LeanTLS.Der.NameMatch
/-!
# X.509 certificates (RFC 5280): parsing, signatures, hostname matching, path validation

Everything here is pure; `LeanTLS.TrustStore` loads roots from disk and `LeanTLS.Client`
calls `validate` with the current time.

Parsing (`parse`): `Der.parseCertificate` accepts exactly the DER encodings (X.690) of RFC 5280
certificates (`Der.parseCertificate_iff`; no BER, no trailing bytes, outer signatureAlgorithm
equal to the TBS signature field, times that are real dates); `toCert` then reads the key, the
signature parameters and the extensions, failing closed (`LeanTLS.Spec.X509Parse`).

Policy (deliberately conservative):
* keys: RSA (rsaEncryption, NULL parameters, modulus 1024–8192 bits, odd exponent `3 ≤ e < 2^32`),
  EC P-256/P-384/P-521 named curves with a valid uncompressed point (SEC1 §2.3.4);
* signatures: RSA PKCS#1 v1.5 with SHA-256/384/512, RSASSA-PSS (RFC 4055 parameters: SHA-256/
  384/512, MGF1 with the same hash, salt length = hash length, trailer 1; keys with the
  rsaEncryption OID), ECDSA P-256/P-384/P-521 with SHA-256/384/512; nothing with MD5 or SHA-1;
* every certificate in the path must be inside its validity period, including a trust anchor
  that signs the next certificate;
* every certificate that signs another one (intermediates and trust anchors alike) must assert
  `basicConstraints cA=TRUE`, have `keyCertSign` if `keyUsage` is present, `serverAuth` or
  `anyExtendedKeyUsage` if `extendedKeyUsage` is present, and the leaf's names must satisfy its
  `nameConstraints` (dNSName and iPAddress forms, critical or not; a constraint of another form
  rejects the CA), as must the names of every certificate between it and the leaf; an intermediate with a `pathLenConstraint` `n` may have at most `n`
  intermediate certificates below it (RFC 5280 §4.2.1.9; self-issued intermediates are counted
  too, which is stricter than the RFC);
* malformed basicConstraints, keyUsage, subjectAltName, extendedKeyUsage or nameConstraints
  reject the certificate, critical or not; any other critical extension rejects it too
  (`unknownCritical`);
* the leaf must name the host in `subjectAltName` (CN is ignored, as browsers do): an IP address
  host only by an iPAddress entry with the same bytes, a DNS host only by a dNSName entry
  (`nameOk`); if it has `extendedKeyUsage`, it must include `serverAuth`; if it has `keyUsage`, it
  must include `digitalSignature` (its key signs the CertificateVerify);
* at most `maxPool` (8) certificates after the leaf are looked at, and the path search does at
  most `(n+1)·(n+R)` signature checks for `n` of them and `R` roots;
* an issuer's subject name must match the issuer name of the certificate it signs by
  `Der.nameMatch` (RFC 5280 §7.1 as a documented strict subset, `Der.NameMatch`: same number
  of RDNs in the same order, SET OF order inside an RDN ignored, PrintableString/UTF8String
  values compared after ASCII case folding and space folding, anything else octet for octet);
* every CA's name constraints (an intermediate's, and a signing trust anchor's) apply to the
  dNSName/iPAddress subjectAltName entries of every certificate below it in the path, the
  intermediates' own included (RFC 5280 §6.1.3 (b),(c); self-issued intermediates are checked
  too, which is stricter than the RFC). Subject distinguished names are never outside a
  constraint, because a constraint of any other form (directoryName, rfc822Name, …) rejects
  the CA;
* revocation (CRL/OCSP) and certificate policies are not checked.

What is proved (in `LeanTLS.Spec.X509Props`, kernel-checked, no `native_decide`):
* `validate_sound`: every chain `validate` accepts is a `ValidPath` (the conditions above, the
  top certificate signed by a trusted root's key), with `pathLen_at` giving the depth rule;
  `validate_cas`: every CA in the path, the signing trust anchor included, is `CaValid`
  (name constraints `NcOk` among it);
* `hostMatches_iff`: the exact hostname rule; `validate_sigChecks`: the work bound.
Signature verification itself (`signedBy`) is proved against RFC 8017 / SEC 1 / FIPS 180-4 in
`LeanTLS.Spec.SigSound` (`signedBy_sound`, T68).
-/
namespace LeanTLS.X509
open Der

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
  /-- The decoded issuer and subject names (`Der.Name`), compared with `Der.nameMatch`. -/
  issuerName : Der.Name := []
  subjectName : Der.Name := []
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
  /-- nameConstraints (RFC 5280 §4.2.1.10): permitted / excluded dNSName and iPAddress
      subtrees (iPAddress as address ‖ mask). Empty lists = no constraint of that form. -/
  ncPermDns : List String := []
  ncExclDns : List String := []
  ncPermIp : List ByteArray := []
  ncExclIp : List ByteArray := []
  deriving Inhabited

def OID_RSA := "1.2.840.113549.1.1.1"
def OID_EC := "1.2.840.10045.2.1"
def OID_P256 := "1.2.840.10045.3.1.7"
def OID_P384 := "1.3.132.0.34"
def OID_P521 := "1.3.132.0.35"
def OID_RSA_PSS := "1.2.840.113549.1.1.10"
def OID_MGF1 := "1.2.840.113549.1.1.8"

/-- Dotted rendering of an OID. -/
def oidStr (arcs : List Nat) : String := ".".intercalate (arcs.map toString)

/-! ## Algorithm identifiers -/

/-- The certificate signature algorithms LeanTLS verifies, by OID: RSA PKCS#1 v1.5 with SHA-256/
    384/512 (RFC 4055 §5), RSASSA-PSS (RFC 4055 §3), ECDSA with SHA-256/384/512 (RFC 5758 §3.2).
    MD5, SHA-1 and SHA-224 algorithms are not in the table. -/
def sigAlgNames : List (List Nat × String) :=
  [([1, 2, 840, 113549, 1, 1, 11], "1.2.840.113549.1.1.11"),
   ([1, 2, 840, 113549, 1, 1, 12], "1.2.840.113549.1.1.12"),
   ([1, 2, 840, 113549, 1, 1, 13], "1.2.840.113549.1.1.13"),
   ([1, 2, 840, 113549, 1, 1, 10], "1.2.840.113549.1.1.10"),
   ([1, 2, 840, 10045, 4, 3, 2], "1.2.840.10045.4.3.2"),
   ([1, 2, 840, 10045, 4, 3, 3], "1.2.840.10045.4.3.3"),
   ([1, 2, 840, 10045, 4, 3, 4], "1.2.840.10045.4.3.4")]

/-- The name `verifyWith` dispatches on: the dotted OID for the algorithms of `sigAlgNames`,
    `unsupported:<oid>` (never accepted) for every other one. -/
def algName (arcs : List Nat) : String :=
  match sigAlgNames.lookup arcs with
  | some s => s
  | none => "unsupported:" ++ oidStr arcs

def hashArcs : RSA.Hash → List Nat
  | .sha256 => [2, 16, 840, 1, 101, 3, 4, 2, 1]
  | .sha384 => [2, 16, 840, 1, 101, 3, 4, 2, 2]
  | .sha512 => [2, 16, 840, 1, 101, 3, 4, 2, 3]

/-- SHA-256/384/512 only: SHA-1 (`1.3.14.3.2.26`) and SHA-224 are refused. -/
def hashOfArcs (a : List Nat) : Option RSA.Hash :=
  if a = hashArcs .sha256 then some .sha256
  else if a = hashArcs .sha384 then some .sha384
  else if a = hashArcs .sha512 then some .sha512
  else none

def mgf1Arcs : List Nat := [1, 2, 840, 113549, 1, 1, 8]

/-- A hash AlgorithmIdentifier with NULL or absent parameters (RFC 4055 §2.1: "implementations
    MUST accept both"). -/
def hashAlgV (h : RSA.Hash) (withNull : Bool) : Value :=
  algV ⟨hashArcs h, if withNull then some nullV else none⟩

/-- The RSASSA-PSS-params LeanTLS accepts (RFC 4055 §3.1, RFC 8446 §4.2.3): hash
    SHA-256/384/512 (so `[0]` is present: its default is SHA-1), MGF1 with the same hash, salt
    length equal to the hash length (so `[2]` is present: its default is 20), trailer field the
    default 1 (so DER omits `[3]`). -/
def pssV (h : RSA.Hash) (n1 n2 : Bool) : Value :=
  seqV [.cons 0xa0 [hashAlgV h n1], .cons 0xa1 [algV ⟨mgf1Arcs, some (hashAlgV h n2)⟩],
    .cons 0xa2 [intV h.len]]

def decHashAlg (v : Value) : Option (RSA.Hash × Bool) :=
  match decAlg v with
  | some ⟨o, none⟩ => (hashOfArcs o).map (·, false)
  | some ⟨o, some p⟩ => if asNull p = some () then (hashOfArcs o).map (·, true) else none
  | none => none

def decPss : Value → Option (RSA.Hash × Nat)
  | .cons 0x30 [.cons 0xa0 [ha], .cons 0xa1 [ma], .cons 0xa2 [sl]] =>
    match decHashAlg ha, decAlg ma, asNat sl with
    | some (h, _), some ⟨mo, some mp⟩, some n =>
      if mo = mgf1Arcs ∧ (decHashAlg mp).map (·.1) = some h ∧ n = h.len then some (h, n) else none
    | _, _, _ => none
  | _ => none

/-! ## Public keys -/

def rsaArcs : List Nat := [1, 2, 840, 113549, 1, 1, 1]
def ecArcs : List Nat := [1, 2, 840, 10045, 2, 1]
def p256Arcs : List Nat := [1, 2, 840, 10045, 3, 1, 7]
def p384Arcs : List Nat := [1, 3, 132, 0, 34]
def p521Arcs : List Nat := [1, 3, 132, 0, 35]

/-- `RSAPublicKey ::= SEQUENCE { modulus INTEGER, publicExponent INTEGER }` (RFC 8017 A.1.1). -/
def rsaPubV (n e : Nat) : Value := seqV [intV n, intV e]

def decRsaPub : Value → Option (Nat × Nat)
  | .cons 0x30 [a, b] =>
    match asNat a, asNat b with
    | some n, some e => some (n, e)
    | _, _ => none
  | _ => none

/-- Key-size policy: a modulus of 1024 to 8192 bits, an odd exponent `3 ≤ e < 2^32`. This bounds
    the cost of every RSA verification (`powMod` on numbers below `2^8192`, at most 32 squarings). -/
def rsaKeyOk (n e : Nat) : Bool :=
  2 ^ 1023 ≤ n && n < 2 ^ 8192 && 3 ≤ e && e < 2 ^ 32 && e % 2 == 1

def isNullParams : Option Value → Bool
  | some v => asNull v == some ()
  | none => false

/-- The key of a SubjectPublicKeyInfo: rsaEncryption with NULL parameters (RFC 3279 §2.3.1) and
    an `RSAPublicKey` inside policy, or id-ecPublicKey with a named curve (RFC 5480 §2.1.1:
    no implicit or specified curves) P-256, P-384 or P-521 and a valid uncompressed point (SEC1 §2.3.4,
    `Der.decodePoint_iff`). The BIT STRING has no unused bits. -/
def spkiKey (s : Spki) : Except String PubKey :=
  if s.key.unused ≠ 0 then .error "public key BIT STRING with unused bits"
  else if s.alg.oid = rsaArcs then
    if !isNullParams s.alg.params then .error "rsaEncryption parameters must be NULL" else
    match decValue decRsaPub s.key.bytes with
    | some (n, e) =>
      if rsaKeyOk n e then .ok (.rsa ⟨n, e⟩) else .error "RSA key size or exponent outside policy"
    | none => .error "bad RSAPublicKey"
  else if s.alg.oid = ecArcs then
    match s.alg.params.bind asOid with
    | some c =>
      if c = p256Arcs then
        if (EC.P256.decodePoint (toBytes s.key.bytes)).isSome then .ok (.ec OID_P256 (toBytes s.key.bytes))
        else .error "EC public key is not a P-256 point"
      else if c = p384Arcs then
        if (EC.P384.decodePoint (toBytes s.key.bytes)).isSome then .ok (.ec OID_P384 (toBytes s.key.bytes))
        else .error "EC public key is not a P-384 point"
      else if c = p521Arcs then
        if (EC.P521.decodePoint (toBytes s.key.bytes)).isSome then .ok (.ec OID_P521 (toBytes s.key.bytes))
        else .error "EC public key is not a P-521 point"
      else .error s!"unsupported curve {oidStr c}"
    | none => .error "EC public key without a named curve"
  else .error s!"unsupported public key algorithm {oidStr s.alg.oid}"

/-! ## Extensions -/

/-- 7-bit octets as a `String`. -/
def asciiStr (l : List Nat) : String := String.ofList (l.map Char.ofNat)

def dnsOf : GName → Option String
  | .dns s => some (asciiStr s)
  | _ => none

def ipOf : GName → Option ByteArray
  | .ip a => some (toBytes a)
  | _ => none

/-- The first two octets of a KeyUsage BIT STRING, big-endian (bit 0 = `0x8000`). -/
def kuBits (b : BitStr) : Nat := b.bytes.getD 0 0 * 256 + b.bytes.getD 1 0

/-- Apply one extension. The extensions LeanTLS acts on (basicConstraints, keyUsage,
    subjectAltName, extendedKeyUsage, nameConstraints) must decode (`decValue`, exactly one DER
    value of the RFC 5280 type), critical or not, or the certificate is rejected; any other
    extension marked critical is remembered in `unknownCritical`; other non-critical ones are
    ignored. -/
def applyExt (c : Cert) (e : Ext) : Except String Cert :=
  if e.oid = oidBasicConstraints then
    match decValue decBC e.value with
    | some b => .ok { c with isCA := b.ca, pathLen := b.pathLen }
    | none => .error "malformed basicConstraints"
  else if e.oid = oidKeyUsage then
    match decValue decKU e.value with
    | some b => .ok { c with keyUsage := some (kuBits b) }
    | none => .error "malformed keyUsage"
  else if e.oid = oidSubjectAltName then
    match decValue decSAN e.value with
    | some gs => .ok { c with dnsNames := gs.filterMap dnsOf, ipAddrs := gs.filterMap ipOf }
    | none => .error "malformed subjectAltName"
  else if e.oid = oidExtKeyUsage then
    match decValue decEKU e.value with
    | some l => .ok { c with ekuServerAuth := some (l.contains oidServerAuth || l.contains oidAnyEku) }
    | none => .error "malformed extendedKeyUsage"
  else if e.oid = oidNameConstraints then
    match decValue decNC e.value with
    | some n =>
      let p := n.permitted.getD []
      let x := n.excluded.getD []
      .ok { c with ncPermDns := p.filterMap dnsOf, ncExclDns := x.filterMap dnsOf,
                   ncPermIp := p.filterMap ipOf, ncExclIp := x.filterMap ipOf }
    | none => .error "malformed or unsupported nameConstraints"
  else if e.critical then .ok { c with unknownCritical := oidStr e.oid :: c.unknownCritical }
  else .ok c

def applyExts : Cert → List Ext → Except String Cert
  | c, [] => .ok c
  | c, e :: es =>
    match applyExt c e with
    | .ok c' => applyExts c' es
    | .error m => .error m

/-- Unix seconds of a certificate time (`ASN1.daysFromCivil`). -/
def unixTime (t : Time) : Int :=
  ASN1.daysFromCivil t.year t.month t.day * 86400 + t.hour * 3600 + t.minute * 60 + t.second

/-- The LeanTLS view of a decoded certificate. -/
def toCert (der : ByteArray) (C : Certificate) : Except String Cert :=
  if C.sig.unused ≠ 0 then .error "signature BIT STRING with unused bits" else
  match spkiKey C.tbs.spki with
  | .error m => .error m
  | .ok key =>
    let sigAlg := algName C.sigAlg.oid
    let pss : Except String (Option (RSA.Hash × Nat)) :=
      if sigAlg = OID_RSA_PSS then
        match C.sigAlg.params.bind decPss with
        | some p => .ok (some p)
        | none => .error "bad or unsupported RSASSA-PSS parameters"
      else .ok none
    match pss with
    | .error m => .error m
    | .ok pss =>
      applyExts {
        der, tbs := toBytes (tbsV C.tbs).encode, sigAlg, signature := toBytes C.sig.bytes,
        issuer := toBytes (nameV C.tbs.issuer).encode, subject := toBytes (nameV C.tbs.subject).encode,
        issuerName := C.tbs.issuer, subjectName := C.tbs.subject,
        notBefore := unixTime C.tbs.validity.notBefore, notAfter := unixTime C.tbs.validity.notAfter,
        key, pss } (C.tbs.exts.getD [])

/-- Parse a DER certificate: `Der.parseCertificate` (sound and complete for DER and RFC 5280's
    structure, `Der.parseCertificate_iff`), then `toCert`. -/
def parse (der : ByteArray) : Except String Cert :=
  match parseCertificate (octets der) with
  | some C => toCert der C
  | none => .error "not a DER-encoded X.509 certificate (RFC 5280)"

/-! ## signatures -/

def curveOf : String → Option EC.Curve
  | "1.2.840.10045.3.1.7" => some EC.P256
  | "1.3.132.0.34" => some EC.P384
  | "1.3.132.0.35" => some EC.P521
  | _ => none

/-- The hash of a PKCS#1 v1.5 signature algorithm OID (RFC 4055 §5). -/
def rsaSigHash : String → Option RSA.Hash
  | "1.2.840.113549.1.1.11" => some .sha256
  | "1.2.840.113549.1.1.12" => some .sha384
  | "1.2.840.113549.1.1.13" => some .sha512
  | _ => none

/-- The hash of an ECDSA signature algorithm OID (RFC 5758 §3.2). -/
def ecSigHash : String → Option RSA.Hash
  | "1.2.840.10045.4.3.2" => some .sha256
  | "1.2.840.10045.4.3.3" => some .sha384
  | "1.2.840.10045.4.3.4" => some .sha512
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
  match key, rsaSigHash sigAlg, ecSigHash sigAlg with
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
(child, issuer) pair, into `edgeMatrix` and `rootRow`; `dfs` then reads those Booleans and
compares names (`ncOk`, no signature checks): a depth-first search over the simple paths from
the leaf (no certificate twice on a path, at most `maxPool + 1` levels), so a server cannot make
the client loop or verify more than `(n+1)·(n+R)` signatures. Following whole paths (rather
than visiting each certificate once) lets every CA's name constraints be checked against all
the certificates below it on that path, and finds a path whenever one passes all checks. -/

def KU_DIGITAL_SIGNATURE : Nat := 0x8000
def KU_KEY_CERT_SIGN : Nat := 0x0400

def timeOk (c : Cert) (now : Int) : Bool := c.notBefore ≤ now && now ≤ c.notAfter

/-- Depth-independent checks on an issuing certificate (an intermediate or a trust anchor that
    signs the next certificate): inside its validity period, no unknown critical extension,
    `cA=TRUE`, `keyCertSign` if it has a `keyUsage` extension, and `serverAuth` or
    `anyExtendedKeyUsage` if it has an `extendedKeyUsage` extension (CA/B Forum BR §7.1.2.2, as
    OpenSSL and browsers apply it to intermediates). -/
def issuerOk (now : Int) (i : Cert) : Bool :=
  timeOk i now && i.unknownCritical.isEmpty && i.isCA &&
    i.keyUsage.all (fun ku => ku &&& KU_KEY_CERT_SIGN != 0) && i.ekuServerAuth.getD true

/-! ### name constraints (RFC 5280 §4.2.1.10)

A CA's `nameConstraints` restrict the leaf's subjectAltName dNSName and iPAddress entries
(critical or not, `applyExt`). dNSName: a base is a suffix of whole labels (case-insensitive,
`labels`); `example.com` covers `example.com` and every name under it, `.example.com` (leading
dot, as OpenSSL reads it) only names under it, the empty base every name. A wildcard leaf name
`*.rest` is excluded also when the excluded base lies under `rest` (the wildcard could stand
for it). iPAddress: a base is address ‖ mask (8 or 32 octets); an address is covered when it has
the same length and agrees with the base address on every bit of the mask. A name is
acceptable when it is covered by a permitted base of its form (if there are any) and by no
excluded base. -/

/-- `name` (labels) lies in the subtree of the dNSName base `base` (labels). -/
def dnsWithin (base name : List String) : Bool :=
  match base with
  | [""] => true
  | "" :: rest => rest.isSuffixOf name && rest.length < name.length
  | _ => base.isSuffixOf name

/-- A wildcard name `*.rest` could stand for a name in the subtree of `base`. -/
def wildReaches (base name : List String) : Bool :=
  match name with
  | "*" :: rest => rest.isSuffixOf base
  | _ => false

def dnsNameOk (perm excl : List String) (name : String) : Bool :=
  (perm.isEmpty || perm.any (fun b => dnsWithin (labels b) (labels name))) &&
    !excl.any (fun b => dnsWithin (labels b) (labels name) || wildReaches (labels b) (labels name))

/-- `ip` lies in the iPAddress subtree `base` (address ‖ mask). -/
def ipWithin (base ip : ByteArray) : Bool :=
  base.size == 2 * ip.size &&
    (List.range ip.size).all fun k =>
      ((octets ip).getD k 0 &&& (octets base).getD (ip.size + k) 0) ==
        ((octets base).getD k 0 &&& (octets base).getD (ip.size + k) 0)

def ipNameOk (perm excl : List ByteArray) (ip : ByteArray) : Bool :=
  (perm.isEmpty || perm.any (ipWithin · ip)) && !excl.any (ipWithin · ip)

/-- The leaf's names satisfy the name constraints of `ca`. -/
def ncOk (ca leaf : Cert) : Bool :=
  leaf.dnsNames.all (dnsNameOk ca.ncPermDns ca.ncExclDns) &&
    leaf.ipAddrs.all (ipNameOk ca.ncPermIp ca.ncExclIp)

/-- RFC 5280 §4.2.1.9: a CA with `pathLenConstraint` `pl` may have at most `pl` intermediate
    certificates below it in the path; `depth` is that number. -/
def pathLenOk (pathLen : Option Nat) (depth : Nat) : Bool := pathLen.all (depth ≤ ·)

/-- `i` may have issued `c` in a path for `leaf`: names chain (`Der.nameMatch`), `i` passes `issuerOk`, the leaf's
    names satisfy `i`'s name constraints, and `c`'s signature verifies under `i`'s key (checked
    last, so at most one signature check). -/
def issues (now : Int) (leaf i c : Cert) : Bool :=
  nameMatch i.subjectName c.issuerName && issuerOk now i && ncOk i leaf && signedBy c i.key

/-- The most certificates after the leaf that are considered; later ones are ignored. -/
def maxPool : Nat := 8

/-- The certificates after the leaf that path building may use. -/
def poolOf (chain : List ByteArray) : List Cert :=
  ((chain.drop 1).take maxPool).filterMap fun d => (parse d).toOption

/-- Row `c` (for `(leaf :: pool)[c]`), column `j` (for `pool[j]`): `pool[j]` issued it. -/
def edgeMatrix (now : Int) (leaf : Cert) (pool : List Cert) : List (List Bool) :=
  (leaf :: pool).map fun c => pool.map fun i => issues now leaf i c

/-- Which trusted roots issued `c` in a path for `leaf`: the same checks as `issues` (a trust
    anchor that signs a certificate must be a CA, `issuerOk`, and its name constraints apply),
    except `pathLenConstraint` (RFC 5280 §6.1 does not apply the anchor's). -/
def rootRow (now : Int) (leaf : Cert) (roots : List Cert) (c : Cert) : List Bool :=
  roots.map fun r => issues now leaf r c

/-- Depth-first search over the paths from the leaf. `c` is the index of the current top
    certificate in `leaf :: pool`, `path` the certificates from it down to the leaf (head = the
    certificate at `c`), `onPath` their indices. A path ends when its top certificate is a
    trusted root (`top`) or a trusted root issued it (`rootEdges`) and that root's name
    constraints hold for every certificate of the path; it grows by `pool[j]` when `pool[j]`
    issued the top certificate (`edges`), is not on the path yet, its pathLen allows the
    `path.length - 1` intermediates below it, and its name constraints hold for every
    certificate of the path. `edges`, `top` and `rootEdges` are computed once, before the
    search: no signature checks happen here (`ncOk` compares names only). -/
def dfs (roots pool : List Cert) (edges : List (List Bool)) (top : List Bool)
    (rootEdges : List (List Bool)) : Nat → Nat → List Nat → List Cert → Bool
  | 0, _, _, _ => false
  | fuel + 1, c, onPath, path =>
    top.getD c false ||
      (List.range roots.length).any (fun k =>
        (rootEdges.getD c []).getD k false && path.all (ncOk (roots.getD k default) ·)) ||
      (List.range pool.length).any fun j =>
        !onPath.contains (j + 1) && pathLenOk (pool.getD j default).pathLen (path.length - 1) &&
          (edges.getD c []).getD j false && path.all (ncOk (pool.getD j default) ·) &&
          dfs roots pool edges top rootEdges fuel (j + 1) ((j + 1) :: onPath)
            (pool.getD j default :: path)

/-- A path from `leaf` through `pool` to a trust anchor exists. -/
def chainOk (roots pool : List Cert) (now : Int) (leaf : Cert) : Bool :=
  dfs roots pool (edgeMatrix now leaf pool)
    ((leaf :: pool).map fun c => roots.any (fun r => r.der == c.der))
    ((leaf :: pool).map (rootRow now leaf roots))
    (pool.length + 1) 0 [0] [leaf]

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
