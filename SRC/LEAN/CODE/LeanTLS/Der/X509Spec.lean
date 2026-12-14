import LeanTLS.Der.Spec
/-!
# RFC 5280 certificate structures — the specification

ASN.1-level types for the parts of an X.509 v1/v2/v3 certificate (RFC 5280 §4.1, Appendix A.1)
and of the extensions LeanTLS acts on (§4.2.1.3, .6, .9, .10, .12), each with its DER encoding
as a `Value` (`…V`), and the conditions RFC 5280 / DER put on them (`…WF`). The encodings are
written from the ASN.1 module, independently of the decoders in `LeanTLS.Der.X509Decode`;
`LeanTLS.Der.X509Props` proves that each decoder accepts exactly these encodings.

Deviations, all stricter than or equal to RFC 5280 unless noted:
* `AttributeValue` (inside names) is any DER value (`ANY DEFINED BY`); names are compared byte
  for byte by LeanTLS, so their contents are not interpreted. The DER ordering of the elements
  of a multi-valued RDN (`SET OF`, X.690 §11.6) is **not** checked (accepted in any order).
* GeneralName forms other than dNSName and iPAddress are kept as values with one of their tags
  and are not interpreted.
* In nameConstraints only dNSName and iPAddress subtrees are supported; any other form makes the
  extension (and so the certificate) unacceptable.
-/
namespace LeanTLS.Der

/-- `AlgorithmIdentifier ::= SEQUENCE { algorithm OBJECT IDENTIFIER, parameters ANY OPTIONAL }` -/
structure AlgId where
  oid : List Nat
  params : Option Value
  deriving Inhabited

def algV (a : AlgId) : Value := seqV (oidV a.oid :: a.params.toList)

def AlgId.WF (a : AlgId) : Prop := OidWF a.oid

/-- `AttributeTypeAndValue ::= SEQUENCE { type OBJECT IDENTIFIER, value ANY }` -/
abbrev Atv := List Nat × Value
/-- `RelativeDistinguishedName ::= SET SIZE (1..MAX) OF AttributeTypeAndValue` -/
abbrev Rdn := List Atv
/-- `Name ::= SEQUENCE OF RelativeDistinguishedName` (the only CHOICE, rdnSequence) -/
abbrev Name := List Rdn

def atvV (a : Atv) : Value := seqV [oidV a.1, a.2]
def rdnV (r : Rdn) : Value := setV (r.map atvV)
def nameV (n : Name) : Value := seqV (n.map rdnV)

def RdnWF (r : Rdn) : Prop := r ≠ [] ∧ ∀ a ∈ r, OidWF a.1
def NameWF (n : Name) : Prop := ∀ r ∈ n, RdnWF r

/-- `Validity ::= SEQUENCE { notBefore Time, notAfter Time }` -/
structure Validity where
  notBefore : Time
  notAfter : Time
  deriving Inhabited

def validityV (v : Validity) : Value := seqV [timeV v.notBefore, timeV v.notAfter]

/-- `SubjectPublicKeyInfo ::= SEQUENCE { algorithm AlgorithmIdentifier, subjectPublicKey BIT STRING }` -/
structure Spki where
  alg : AlgId
  key : BitStr
  deriving Inhabited

def spkiV (s : Spki) : Value := seqV [algV s.alg, bitsV s.key]

/-- `Extension ::= SEQUENCE { extnID OBJECT IDENTIFIER, critical BOOLEAN DEFAULT FALSE,
    extnValue OCTET STRING }`. DER omits a FALSE `critical` (X.690 §11.5). -/
structure Ext where
  oid : List Nat
  critical : Bool
  value : List Nat
  deriving Inhabited

def extV (e : Ext) : Value :=
  seqV (oidV e.oid :: ((if e.critical then [boolV true] else []) ++ [octV e.value]))

/-- `TBSCertificate` (RFC 5280 §4.1). `version` is 0, 1 or 2 (v1, v2, v3); DER omits the
    DEFAULT v1. The unique identifiers are `[1]`/`[2] IMPLICIT BIT STRING`, the extensions
    `[3] EXPLICIT Extensions`. -/
structure Tbs where
  version : Nat
  serial : Int
  sigAlg : AlgId
  issuer : Name
  validity : Validity
  subject : Name
  spki : Spki
  issuerUID : Option BitStr
  subjectUID : Option BitStr
  exts : Option (List Ext)
  deriving Inhabited

def uidV (tag : Nat) (b : BitStr) : Value := .prim tag (b.unused :: b.bytes)

def tbsV (t : Tbs) : Value := seqV (
  (if t.version = 0 then [] else [.cons 0xa0 [intV t.version]]) ++
  [intV t.serial, algV t.sigAlg, nameV t.issuer, validityV t.validity, nameV t.subject,
    spkiV t.spki] ++
  (t.issuerUID.map (uidV 0x81)).toList ++ (t.subjectUID.map (uidV 0x82)).toList ++
  (t.exts.map fun es => Value.cons 0xa3 [seqV (es.map extV)]).toList)

/-- RFC 5280 §4.1.2.1: v2 when unique identifiers are present, v3 when extensions are;
    §4.1.2.9: `Extensions ::= SEQUENCE SIZE (1..MAX)`, and §4.2: "A certificate MUST NOT include
    more than one instance of a particular extension". -/
def Tbs.WF (t : Tbs) : Prop :=
  t.version ≤ 2 ∧ t.sigAlg.WF ∧ NameWF t.issuer ∧ t.validity.notBefore.WF ∧
  t.validity.notAfter.WF ∧ NameWF t.subject ∧ t.spki.alg.WF ∧ t.spki.key.WF ∧
  (∀ b, t.issuerUID = some b → b.WF ∧ 1 ≤ t.version) ∧
  (∀ b, t.subjectUID = some b → b.WF ∧ 1 ≤ t.version) ∧
  (∀ es, t.exts = some es → t.version = 2 ∧ es ≠ [] ∧ (∀ e ∈ es, OidWF e.oid) ∧
    (es.map (·.oid)).Nodup)

/-- `Certificate ::= SEQUENCE { tbsCertificate, signatureAlgorithm, signatureValue BIT STRING }` -/
structure Certificate where
  tbs : Tbs
  sigAlg : AlgId
  sig : BitStr
  deriving Inhabited

def certV (c : Certificate) : Value := seqV [tbsV c.tbs, algV c.sigAlg, bitsV c.sig]

/-- RFC 5280 §4.1.1.2: "This field MUST contain the same algorithm identifier as the signature
    field in the sequence tbsCertificate": the two encode to the same octets (for well-formed
    values that is the same value, `encode_inj`). -/
def Certificate.WF (c : Certificate) : Prop :=
  c.tbs.WF ∧ c.sigAlg.WF ∧ c.sig.WF ∧ (algV c.sigAlg).encode = (algV c.tbs.sigAlg).encode

/-! ## Extensions LeanTLS acts on -/

/-- `GeneralName` (§4.2.1.6). dNSName `[2] IA5String`, iPAddress `[7] OCTET STRING`; the other
    forms (`[0]`, `[1]`, `[3]`–`[6]`, `[8]`) are kept as values. -/
inductive GName where
  | dns (s : List Nat)
  | ip (a : List Nat)
  | other (v : Value)
  deriving Inhabited

def gnV : GName → Value
  | .dns s => .prim 0x82 s
  | .ip a => .prim 0x87 a
  | .other v => v

/-- Tags of the GeneralName forms that are not interpreted. -/
def otherGNTags : List Nat := [0xa0, 0x81, 0xa3, 0xa4, 0xa5, 0x86, 0x88]

/-- In subjectAltName: a dNSName is IA5 (7-bit), an iPAddress is 4 (IPv4) or 16 (IPv6) octets
    (§4.2.1.6). -/
def GName.WF : GName → Prop
  | .dns s => ∀ c ∈ s, c < 128
  | .ip a => a.length = 4 ∨ a.length = 16
  | .other v => v.tag ∈ otherGNTags

/-- `SubjectAltName ::= GeneralNames ::= SEQUENCE SIZE (1..MAX) OF GeneralName` -/
def sanV (l : List GName) : Value := seqV (l.map gnV)
def SanWF (l : List GName) : Prop := l ≠ [] ∧ ∀ g ∈ l, g.WF

/-- `BasicConstraints ::= SEQUENCE { cA BOOLEAN DEFAULT FALSE, pathLenConstraint INTEGER (0..MAX)
    OPTIONAL }`; DER omits a FALSE `cA`. -/
structure BCons where
  ca : Bool
  pathLen : Option Nat
  deriving Inhabited, DecidableEq

def bcV (b : BCons) : Value :=
  seqV ((if b.ca then [boolV true] else []) ++ (b.pathLen.map fun n => intV n).toList)

/-- `KeyUsage ::= BIT STRING` (a named bit list). DER removes trailing zero bits (X.690
    §11.2.2), so the last used bit is 1; and RFC 5280 §4.2.1.3: "at least one of the bits MUST
    be set to 1". -/
def KuWF (b : BitStr) : Prop :=
  b.WF ∧ b.bytes ≠ [] ∧ (b.bytes.getLast?.getD 0) / 2 ^ b.unused % 2 = 1

/-- `ExtKeyUsageSyntax ::= SEQUENCE SIZE (1..MAX) OF KeyPurposeId` -/
def ekuV (l : List (List Nat)) : Value := seqV (l.map oidV)
def EkuWF (l : List (List Nat)) : Prop := l ≠ [] ∧ ∀ o ∈ l, OidWF o

/-- A name-constraint base (§4.2.1.10): a dNSName, or an iPAddress as address and mask
    (8 octets for IPv4, 32 for IPv6). -/
def NcBaseWF : GName → Prop
  | .dns s => ∀ c ∈ s, c < 128
  | .ip a => a.length = 8 ∨ a.length = 32
  | .other _ => False

/-- `NameConstraints ::= SEQUENCE { permittedSubtrees [0] GeneralSubtrees OPTIONAL,
    excludedSubtrees [1] GeneralSubtrees OPTIONAL }`,
    `GeneralSubtrees ::= SEQUENCE SIZE (1..MAX) OF GeneralSubtree`,
    `GeneralSubtree ::= SEQUENCE { base GeneralName, minimum [0] DEFAULT 0, maximum [1] OPTIONAL }`.
    RFC 5280: "the minimum and maximum fields are not used with any name forms, thus, the
    minimum MUST be zero, and maximum MUST be absent" (so DER omits both). -/
structure NCons where
  permitted : Option (List GName)
  excluded : Option (List GName)
  deriving Inhabited

def subtreesV (tag : Nat) (l : List GName) : Value := .cons tag (l.map fun g => seqV [gnV g])

def ncV (n : NCons) : Value :=
  seqV ((n.permitted.map (subtreesV 0xa0)).toList ++ (n.excluded.map (subtreesV 0xa1)).toList)

/-- "Conforming CAs MUST NOT issue certificates where name constraints is an empty sequence";
    each list has at least one subtree; only dNSName and iPAddress bases are supported. -/
def NConsWF (n : NCons) : Prop :=
  (n.permitted.isSome ∨ n.excluded.isSome) ∧
  (∀ l, n.permitted = some l → l ≠ [] ∧ ∀ g ∈ l, NcBaseWF g) ∧
  (∀ l, n.excluded = some l → l ≠ [] ∧ ∀ g ∈ l, NcBaseWF g)

/-! ## Object identifiers -/

def oidBasicConstraints : List Nat := [2, 5, 29, 19]
def oidKeyUsage : List Nat := [2, 5, 29, 15]
def oidSubjectAltName : List Nat := [2, 5, 29, 17]
def oidExtKeyUsage : List Nat := [2, 5, 29, 37]
def oidNameConstraints : List Nat := [2, 5, 29, 30]
def oidServerAuth : List Nat := [1, 3, 6, 1, 5, 5, 7, 3, 1]
def oidAnyEku : List Nat := [2, 5, 29, 37, 0]

end LeanTLS.Der
