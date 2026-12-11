import LeanTLS.Der.PrivKeySpec
import LeanTLS.Der.X509Decode
/-!
# Private-key decoders (the code that runs)

Each decoder takes a DER `Value` (from `Der.decode`) and returns the ASN.1-level structure, or
`none`; `LeanTLS.Der.PrivKeyProps` proves each accepts exactly the encodings of
`LeanTLS.Der.PrivKeySpec`.
-/
namespace LeanTLS.Der

def decRsaPriv : Value → Option RsaPriv
  | .cons 0x30 [v, n, e, d, p, q, dp, dq, qi] =>
    if asNat v = some 0 then
      (asNat n).bind fun n => (asNat e).bind fun e => (asNat d).bind fun d =>
      (asNat p).bind fun p => (asNat q).bind fun q => (asNat dp).bind fun dp =>
      (asNat dq).bind fun dq => (asNat qi).map fun qi => ⟨n, e, d, p, q, dp, dq, qi⟩
    else none
  | _ => none

/-- `[0] ECParameters` (namedCurve only). -/
def decCurve : Value → Option (List Nat)
  | .cons 0xa0 [o] => asOid o
  | _ => none

/-- `[1] BIT STRING`. -/
def decPubBits : Value → Option BitStr
  | .cons 0xa1 [b] => asBits b
  | _ => none

def decEcPriv : Value → Option EcPriv
  | .cons 0x30 (v :: k :: rest) =>
    if asNat v = some 1 then
      (asOct k).bind fun key =>
        match optF 0xa0 decCurve rest with
        | some (c, rest') =>
          match optF 0xa1 decPubBits rest' with
          | some (p, []) => some ⟨key, c, p⟩
          | _ => none
        | none => none
    else none
  | _ => none

def decPkcs8 : Value → Option Pkcs8
  | .cons 0x30 [v, a, k] =>
    (asNat v).bind fun ver =>
      if ver = 0 ∨ ver = 1 then
        (decAlg a).bind fun alg => (asOct k).map fun key => ⟨ver, alg, key⟩
      else none
  | _ => none

/-- Exactly one DER value (no trailing octets), decoded with `dec`. -/
def parseWith {α : Type} (dec : Value → Option α) (s : List Nat) : Option α :=
  (decode s).bind dec

def isRsaAlg (a : AlgId) : Bool :=
  a.oid == oidRsaEncryption && match a.params with
    | some (.prim 5 []) => true
    | _ => false

def isEcP256Alg (a : AlgId) : Bool :=
  a.oid == oidEcPublicKey && match a.params with
    | some (.prim 6 c) => c == oidBytes oidP256
    | _ => false

end LeanTLS.Der
