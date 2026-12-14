import LeanTLS.X509
import LeanTLS.Der.Sec1
import LeanTLS.Spec.RSASpec
import LeanTLS.Curve.Spec
/-!
# Words the specifications use: certificates and signatures

Definitions only, moved here from the proof files that introduced them (`Spec/X509Props`,
`Spec/X509Parse`, `Spec/RSAProps`, `Spec/SigSound`) so that the specifications can be stated
without importing any proof. Names and namespaces are unchanged.
-/

namespace LeanTLS.Spec.RSAProps
open LeanTLS LeanTLS.Spec.PKCS1

/-- A byte array as an octet string. -/
def toL (b : ByteArray) : Octets := b.data.toList

/-- The code's hash names as the specification's. -/
def hashAlg : RSA.Hash → HashAlg
  | .sha256 => .sha256
  | .sha384 => .sha384
  | .sha512 => .sha512

end LeanTLS.Spec.RSAProps

namespace LeanTLS.X509

/-- The label-level rule. -/
def LabelsMatch (ps hs : List String) : Prop :=
  ("*" ∉ ps ∧ "" ∉ ps ∧ hs = ps) ∨
  (∃ x rest, ps = "*" :: rest ∧ hs = x :: rest ∧ x ≠ "" ∧ 2 ≤ rest.length ∧ "*" ∉ rest ∧ "" ∉ rest)

/-- The host-level rule, on normalised names (see the module docstring). -/
def NameMatches (pattern host : String) : Prop :=
  (['*'] ∉ (normName pattern).splitOn '.' ∧ [] ∉ (normName pattern).splitOn '.' ∧
      normName host = normName pattern) ∨
  (∃ x rest : List Char,
      normName pattern = '*' :: '.' :: rest ∧ normName host = x ++ '.' :: rest ∧
      x ≠ [] ∧ '.' ∉ x ∧ 2 ≤ (rest.splitOn '.').length ∧
      ['*'] ∉ rest.splitOn '.' ∧ [] ∉ rest.splitOn '.')

/-- RFC 5280 §4.2.1.10 for dNSName, on labels: the empty base covers every name; a base
    `.d` (first label empty) covers the names with at least one label in front of `d`; any other
    base `d` covers `d` itself and the names with labels in front of it. -/
def DnsWithin (b n : List String) : Prop :=
  b = [""] ∨ (∃ r, r ≠ [] ∧ b = "" :: r ∧ ∃ pre, pre ≠ [] ∧ n = pre ++ r) ∨
    (b.head? ≠ some "" ∧ ∃ pre, n = pre ++ b)

/-- A wildcard name `*.rest` could stand for a name under the base `b`. -/
def WildReaches (b n : List String) : Prop := ∃ rest, n = "*" :: rest ∧ ∃ pre, b = pre ++ rest

/-- iPAddress: `base` is address ‖ mask for addresses of `ip`'s length, and `ip` agrees with
    the address on every bit of the mask. -/
def IpWithin (base ip : ByteArray) : Prop :=
  base.size = 2 * ip.size ∧ ∀ k < ip.size,
    (Der.octets ip).getD k 0 &&& (Der.octets base).getD (ip.size + k) 0 =
      (Der.octets base).getD k 0 &&& (Der.octets base).getD (ip.size + k) 0

/-- **The leaf's names satisfy `ca`'s name constraints.** Every dNSName / iPAddress entry of
    the leaf lies in some permitted subtree of its form (when `ca` has any) and in no excluded
    subtree; a wildcard dNSName also must not be able to stand for an excluded name. -/
structure NcOk (ca leaf : Cert) : Prop where
  dnsPermitted : ∀ n ∈ leaf.dnsNames, ca.ncPermDns ≠ [] →
    ∃ b ∈ ca.ncPermDns, DnsWithin (labels b) (labels n)
  dnsExcluded : ∀ n ∈ leaf.dnsNames, ∀ b ∈ ca.ncExclDns,
    ¬ DnsWithin (labels b) (labels n) ∧ ¬ WildReaches (labels b) (labels n)
  ipPermitted : ∀ a ∈ leaf.ipAddrs, ca.ncPermIp ≠ [] → ∃ b ∈ ca.ncPermIp, IpWithin b a
  ipExcluded : ∀ a ∈ leaf.ipAddrs, ∀ b ∈ ca.ncExclIp, ¬ IpWithin b a

/-- What every certificate that signs another one in the path must satisfy (intermediates and
    a trust anchor that is not the top certificate itself): a CA (`cA=TRUE`, `keyCertSign` if it
    has `keyUsage`), inside its validity period, no unknown critical extension, `serverAuth` or
    `anyExtendedKeyUsage` if it has `extendedKeyUsage`, and the leaf satisfies its name
    constraints. -/
structure CaValid (now : Int) (leaf ca : Cert) : Prop where
  isCA : ca.isCA = true
  keyCertSign : ∀ ku, ca.keyUsage = some ku → ku &&& KU_KEY_CERT_SIGN ≠ 0
  notBefore : ca.notBefore ≤ now
  notAfter : now ≤ ca.notAfter
  noUnknownCritical : ca.unknownCritical = []
  serverAuth : ca.ekuServerAuth ≠ some false
  nameConstraints : NcOk ca leaf

/-- `c`, the top of the path `path` (`c` and every certificate below it), is a trusted root
    itself, or a trusted root that is a valid CA (`CaValid`), whose subject name matches `c`'s
    issuer name (`Der.NameMatch`) and whose name constraints every certificate of the path
    satisfies, signed it. -/
def Anchored (roots : List Cert) (now : Int) (leaf c : Cert) (path : List Cert) : Prop :=
  ∃ r ∈ roots, r.der = c.der ∨ (Der.NameMatch r.subjectName c.issuerName ∧
    signedBy c r.key = true ∧ CaValid now leaf r ∧ ∀ x ∈ path, NcOk r x)

/-- `ca` legitimately issued `child` in a path for `leaf`, where `depth` intermediates lie below
    `ca` in the path. -/
structure IssuerValid (now : Int) (leaf child ca : Cert) (depth : Nat) : Prop where
  name : Der.NameMatch ca.subjectName child.issuerName
  signature : signedBy child ca.key = true
  valid : CaValid now leaf ca
  pathLen : ∀ pl, ca.pathLen = some pl → depth ≤ pl

/-- `PathUp roots now leaf below c d [i₁, …, iₖ]`: `i₁` issued `c` (with `d` intermediates below
    `i₁`) and `c` and every certificate in `below` (those under `c` in the path) satisfy `i₁`'s
    name constraints (RFC 5280 §6.1.3 (b),(c)), `i₂` issued `i₁` likewise, …, and the top
    certificate is `Anchored` for the whole path. -/
def PathUp (roots : List Cert) (now : Int) (leaf : Cert) :
    List Cert → Cert → Nat → List Cert → Prop
  | below, c, _, [] => Anchored roots now leaf c (c :: below)
  | below, c, d, i :: is => IssuerValid now leaf c i d ∧ (∀ x ∈ c :: below, NcOk i x) ∧
      PathUp roots now leaf (c :: below) i (d + 1) is

/-- The leaf names the host: an IP address host (`IP.hostIP host = some ip`) by an iPAddress
    entry with exactly those bytes; any other host is not an IP literal and matches a dNSName
    entry by the RFC 6125 rule (`NameMatches`). -/
def NameOk (leaf : Cert) (host : String) : Prop :=
  (∀ ip, IP.hostIP host = some ip → ip ∈ leaf.ipAddrs) ∧
  (IP.hostIP host = none → IP.isIPLiteral host = false ∧ ∃ n ∈ leaf.dnsNames, NameMatches n host)

/-- What the leaf itself must satisfy. -/
structure LeafValid (now : Int) (host : String) (leaf : Cert) : Prop where
  notBefore : leaf.notBefore ≤ now
  notAfter : now ≤ leaf.notAfter
  noUnknownCritical : leaf.unknownCritical = []
  host : NameOk leaf host
  serverAuth : leaf.ekuServerAuth ≠ some false
  digitalSignature : ∀ ku, leaf.keyUsage = some ku → ku &&& KU_DIGITAL_SIGNATURE ≠ 0

/-- **RFC 5280 §6.1 path validation as implemented** (see the module docstring). -/
def ValidPath (roots : List Cert) (now : Int) (host : String) (chain : List ByteArray)
    (leaf : Cert) : Prop :=
  ∃ leafDer, chain.head? = some leafDer ∧ parse leafDer = .ok leaf ∧ LeafValid now host leaf ∧
    ∃ ints : List Cert, ints.length ≤ maxPool ∧
      (∀ x ∈ ints, ∃ d ∈ chain.drop 1, parse d = .ok x) ∧ PathUp roots now leaf [] leaf 0 ints

/-- The number of signature verifications path building can do: one per entry of
    `edgeMatrix` and one per entry of each `rootRow`. These are the only places `signedBy` is
    called during path building; `dfs` checks no signatures. -/
def sigChecks (roots pool : List Cert) (now : Int) (leaf : Cert) : Nat :=
  ((edgeMatrix now leaf pool).map List.length).sum +
    ((leaf :: pool).map fun c => (rootRow now leaf roots c).length).sum

end LeanTLS.X509

namespace LeanTLS.X509
open Der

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

end LeanTLS.X509

namespace LeanTLS.X509
open Spec.PKCS1 Spec.RSAProps

/-- The PKCS#1 v1.5 signature OIDs and their hashes (RFC 4055 §5). -/
def rsaSigAlgs : List (String × RSA.Hash) :=
  [("1.2.840.113549.1.1.11", .sha256), ("1.2.840.113549.1.1.12", .sha384),
   ("1.2.840.113549.1.1.13", .sha512)]

/-- The ECDSA signature OIDs and their hashes (RFC 5758 §3.2). -/
def ecSigAlgs : List (String × RSA.Hash) :=
  [("1.2.840.10045.4.3.2", .sha256), ("1.2.840.10045.4.3.3", .sha384),
   ("1.2.840.10045.4.3.4", .sha512)]

/-- ECDSA on domain `D` over SEC 1 / DER encodings: `pub` is `04 ‖ X ‖ Y` (`len` octets each)
    for a valid public point, `sig` is DER `SEQUENCE { INTEGER r, INTEGER s }`, and SEC 1
    verification holds on the hash value `H`. -/
def EcdsaValid (D : CurveSpec.Domain) [NeZero D.p] (len : Nat) (pub sig : ByteArray)
    (H : List Nat) : Prop :=
  ∃ x y r s : Nat, x < D.p ∧ y < D.p ∧
    CurveSpec.PublicKeyOk D (.aff (Fin.ofNat _ x) (Fin.ofNat _ y)) ∧
    Der.octets pub = 4 :: (Der.padBE len x ++ Der.padBE len y) ∧
    (Der.seqV [Der.intV r, Der.intV s]).WF ∧ Der.octets sig = (Der.seqV [Der.intV r, Der.intV s]).encode ∧
    CurveSpec.Verify D (.aff (Fin.ofNat _ x) (Fin.ofNat _ y)) H r s

/-- The FIPS 180-4 hash of `m` as octets. -/
def hashOf (h : RSA.Hash) (m : ByteArray) : List Nat := ((hashAlg h).hash (toL m)).map (·.toNat)

end LeanTLS.X509
