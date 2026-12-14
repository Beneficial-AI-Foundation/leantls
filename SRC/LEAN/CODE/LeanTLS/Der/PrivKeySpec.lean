import LeanTLS.Der.X509Spec
/-!
# Private-key structures — the specification

The DER encodings (as `Value`s, X.690) of the three private-key containers a TLS server loads,
written from their ASN.1 modules, independently of the decoders in `LeanTLS.Der.PrivKey`;
`LeanTLS.Der.PrivKeyProps` proves that each decoder accepts exactly these encodings.

* PKCS#1 `RSAPrivateKey` (RFC 8017 Appendix A.1.2), two-prime form only: `version` is `0`
  (`two-prime`); version `1` (`multi`, with `otherPrimeInfos`) is **refused**.
* SEC 1 `ECPrivateKey` (RFC 5915 §3): `version` `1` (`ecPrivkeyVer1`), `privateKey` OCTET STRING,
  `[0] parameters` (an `ECParameters`, only the `namedCurve` OBJECT IDENTIFIER choice) OPTIONAL,
  `[1] publicKey` BIT STRING OPTIONAL. Both tagged fields are EXPLICIT (the module uses
  explicit tags).
* PKCS#8 `PrivateKeyInfo` (RFC 5208 §5) / `OneAsymmetricKey` (RFC 5958 §2): `version` `0` (v1)
  or `1` (v2), `privateKeyAlgorithm`, `privateKey` OCTET STRING. The optional `[0] attributes`
  and `[1] publicKey` fields are **refused** (no key LeanTLS loads needs them, and an attribute
  that changes the meaning of the key must not be ignored); a v2 structure without them is
  accepted, as RFC 5958 allows.
-/
namespace LeanTLS.Der

/-- `RSAPrivateKey ::= SEQUENCE { version, modulus, publicExponent, privateExponent, prime1,
prime2, exponent1, exponent2, coefficient }` (RFC 8017 A.1.2), version `two-prime (0)`. -/
structure RsaPriv where
  n : Nat
  e : Nat
  d : Nat
  p : Nat
  q : Nat
  dP : Nat
  dQ : Nat
  qInv : Nat
  deriving Repr, DecidableEq

def rsaPrivV (k : RsaPriv) : Value :=
  seqV [intV 0, intV k.n, intV k.e, intV k.d, intV k.p, intV k.q, intV k.dP, intV k.dQ, intV k.qInv]

/-- `ECPrivateKey ::= SEQUENCE { version INTEGER { ecPrivkeyVer1(1) }, privateKey OCTET STRING,
parameters [0] ECParameters OPTIONAL, publicKey [1] BIT STRING OPTIONAL }` (RFC 5915 §3), with
`ECParameters ::= CHOICE { namedCurve OBJECT IDENTIFIER }`. -/
structure EcPriv where
  key : List Nat
  curve : Option (List Nat)
  pub : Option BitStr
  deriving Repr, DecidableEq

def ecPrivV (k : EcPriv) : Value :=
  seqV ([intV 1, octV k.key] ++ (k.curve.map fun o => Value.cons 0xa0 [oidV o]).toList ++
    (k.pub.map fun b => Value.cons 0xa1 [bitsV b]).toList)

def EcPriv.WF (k : EcPriv) : Prop :=
  (∀ o, k.curve = some o → OidWF o) ∧ (∀ b, k.pub = some b → b.WF)

/-- `PrivateKeyInfo ::= SEQUENCE { version Version, privateKeyAlgorithm AlgorithmIdentifier,
privateKey OCTET STRING, attributes [0] IMPLICIT Attributes OPTIONAL }` (RFC 5208 §5), without
`attributes` (and without the RFC 5958 `[1] publicKey`). -/
structure Pkcs8 where
  version : Nat
  alg : AlgId
  key : List Nat

def pkcs8V (k : Pkcs8) : Value := seqV [intV k.version, algV k.alg, octV k.key]

def Pkcs8.WF (k : Pkcs8) : Prop := (k.version = 0 ∨ k.version = 1) ∧ k.alg.WF

/-- `rsaEncryption` (RFC 8017 A.1: `1.2.840.113549.1.1.1`, parameters NULL). -/
def oidRsaEncryption : List Nat := [1, 2, 840, 113549, 1, 1, 1]
/-- `id-ecPublicKey` (RFC 5480 §2.1.1: `1.2.840.10045.2.1`). -/
def oidEcPublicKey : List Nat := [1, 2, 840, 10045, 2, 1]
/-- `secp256r1` (RFC 5480 §2.1.1.1: `1.2.840.10045.3.1.7`). -/
def oidP256 : List Nat := [1, 2, 840, 10045, 3, 1, 7]

/-- The AlgorithmIdentifier of an RSA key: `rsaEncryption` with NULL parameters (RFC 8017 A.1). -/
def rsaAlg : AlgId := ⟨oidRsaEncryption, some nullV⟩
/-- The AlgorithmIdentifier of a P-256 key: `id-ecPublicKey` with the `namedCurve` `secp256r1`
(RFC 5480 §2.1.1, RFC 5915 §1). -/
def ecP256Alg : AlgId := ⟨oidEcPublicKey, some (oidV oidP256)⟩

end LeanTLS.Der
