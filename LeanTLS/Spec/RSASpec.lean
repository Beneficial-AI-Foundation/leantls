import LeanTLS.Spec.SHA2Spec
import LeanTLS.Der.X509Spec
/-!
# RSA signature verification — the specification (RFC 8017)

Written from RFC 8017 (PKCS #1 v2.2), with no reference to the implementation
(`LeanTLS.RSA`); `LeanTLS.Spec.RSAProps` proves that `RSA.verifyPkcs1` and `RSA.verifyPssSalt`
accept exactly the signatures this specification calls valid.

* Octet strings are `List UInt8`. The hash functions are the FIPS 180-4 specification
  (`LeanTLS.Spec.SHA2Spec`), not the code.
* The DigestInfo of EMSA-PKCS1-v1_5 (§9.2 step 2) is built with the DER specification
  (`LeanTLS.Der.Spec`): the fixed prefixes the code uses are a consequence, not an assumption.
* RSASSA-PSS (§8.1.2, §9.1) is stated as the RFC defines what a valid signature *is*: the
  signature representative, raised to `e` mod `n`, is the EMSA-PSS encoding of the message with
  some salt of the agreed length. The verification steps of §9.1.2 are what the code does; the
  theorem is that they accept exactly these signatures.
* Out of scope, as in the RFC's own preconditions: message length limits of the hash functions
  (§9.1.1 step 1, `2^61 − 1` octets for SHA-256) and MGF1's `maskLen ≤ 2^32 · hLen` (§B.2.1
  step 1; masks here are shorter than the modulus).
-/
namespace LeanTLS.Spec.PKCS1

abbrev Octets := List UInt8

/-! ## Data conversion (§4) -/

/-- §4.2 OS2IP: the octets as a base-256 integer, most significant first. -/
def OS2IP (X : Octets) : Nat := X.foldl (fun acc x => 256 * acc + x.toNat) 0

/-- `xLen` base-256 digits of `x`, most significant first (`x mod 256^xLen`). -/
def digits (xLen x : Nat) : Octets := (List.range xLen).map fun i => (x / 256 ^ (xLen - 1 - i)).toUInt8

/-- §4.1 I2OSP: "integer too large" (`none`) if `x ≥ 256^xLen`. -/
def I2OSP (x xLen : Nat) : Option Octets := if 256 ^ xLen ≤ x then none else some (digits xLen x)

/-- The bit length of the modulus (`modBits`): `2^(modBits−1) ≤ n < 2^modBits` (`modBits_spec`). -/
def modBits (n : Nat) : Nat := n.log2 + 1

/-- `k`, the length in octets of the modulus: `256^(k−1) ≤ n < 256^k` (`octLen_spec`). -/
def octLen (n : Nat) : Nat := (modBits n + 7) / 8

/-! ## RSAVP1 (§5.2.2) -/

/-- "If the signature representative `s` is not between 0 and `n − 1`, output 'signature
representative out of range'"; otherwise `m = s^e mod n`. -/
def RSAVP1 (n e s : Nat) : Option Nat := if s < n then some (s ^ e % n) else none

/-! ## Hash functions (FIPS 180-4) and their DigestInfo identifiers -/

inductive HashAlg where
  | sha256 | sha384 | sha512
  deriving DecidableEq, Repr

def HashAlg.hash : HashAlg → Octets → Octets
  | .sha256, M => SHA2.sha256 M
  | .sha384, M => SHA2.sha384 M
  | .sha512, M => SHA2.sha512 M

/-- `hLen`, the length in octets of the hash output. -/
def HashAlg.hLen : HashAlg → Nat
  | .sha256 => 32 | .sha384 => 48 | .sha512 => 64

/-- RFC 8017 Appendix A.2.4: `id-sha256`, `id-sha384`, `id-sha512` (2.16.840.1.101.3.4.2.x). -/
def HashAlg.oid : HashAlg → List Nat
  | .sha256 => [2, 16, 840, 1, 101, 3, 4, 2, 1]
  | .sha384 => [2, 16, 840, 1, 101, 3, 4, 2, 2]
  | .sha512 => [2, 16, 840, 1, 101, 3, 4, 2, 3]

/-! ## RSASSA-PKCS1-v1_5 (§8.2.2, §9.2) -/

/-- §9.2 step 2: the DER encoding of `DigestInfo ::= SEQUENCE { digestAlgorithm
AlgorithmIdentifier, digest OCTET STRING }`, the algorithm with NULL parameters (§9.2 note 1). -/
def digestInfo (h : HashAlg) (H : Octets) : Octets :=
  (Der.seqV [Der.algV ⟨h.oid, some Der.nullV⟩, Der.octV (H.map UInt8.toNat)]).encode.map Nat.toUInt8

/-- §9.2 EMSA-PKCS1-v1_5-ENCODE: `EM = 0x00 ‖ 0x01 ‖ PS ‖ 0x00 ‖ T`, `PS` = `emLen − tLen − 3`
octets `0xff`; "intended encoded message length too short" (`none`) if `emLen < tLen + 11`. -/
def emsaPkcs1Encode (h : HashAlg) (M : Octets) (emLen : Nat) : Option Octets :=
  let T := digestInfo h (h.hash M)
  if emLen < T.length + 11 then none
  else some ([0x00, 0x01] ++ List.replicate (emLen - T.length - 3) 0xff ++ [0x00] ++ T)

/-- §8.2.2 RSASSA-PKCS1-V1_5-VERIFY outputs "valid signature" for public key `(n, e)`, message
`M`, signature `S`: `S` has `k` octets (step 1); `m = RSAVP1((n, e), OS2IP(S))` exists and
`EM = I2OSP(m, k)` (step 2); `EM' = EMSA-PKCS1-v1_5-ENCODE(M, k)` exists (step 3) and `EM = EM'`
(step 4). -/
def Pkcs1Valid (n e : Nat) (h : HashAlg) (M S : Octets) : Prop :=
  S.length = octLen n ∧ ∃ m EM, RSAVP1 n e (OS2IP S) = some m ∧ I2OSP m (octLen n) = some EM ∧
    emsaPkcs1Encode h M (octLen n) = some EM

/-! ## MGF1 (§B.2.1) -/

/-- `T = Hash(mgfSeed ‖ C_0) ‖ Hash(mgfSeed ‖ C_1) ‖ …` for the counters `0 … ⌈maskLen/hLen⌉ − 1`,
`C = I2OSP(counter, 4)`; output the leading `maskLen` octets of `T`. -/
def MGF1 (h : HashAlg) (mgfSeed : Octets) (maskLen : Nat) : Octets :=
  ((List.range ((maskLen + h.hLen - 1) / h.hLen)).flatMap fun counter =>
    h.hash (mgfSeed ++ digits 4 counter)).take maskLen

/-! ## RSASSA-PSS (§8.1.2, §9.1.1) -/

/-- Octet-wise XOR (both strings have the same length where it is used). -/
def xorOctets (a b : Octets) : Octets := List.zipWith (· ^^^ ·) a b

/-- "Set the leftmost `j` bits of the octet to zero" (`j ≤ 8`). -/
def clearTop (j : Nat) (x : UInt8) : UInt8 := (x.toNat % 2 ^ (8 - j)).toUInt8

/-- Apply `clearTop j` to the leftmost octet. -/
def clearLeftmost (j : Nat) : Octets → Octets
  | [] => []
  | x :: r => clearTop j x :: r

/-- §9.1.1 EMSA-PSS-ENCODE(M, emBits) with the salt `salt` (step 4 generates it; here it is an
argument): steps 2–12. `none` is "encoding error" (step 3). -/
def emsaPssEncode (h : HashAlg) (M : Octets) (emBits : Nat) (salt : Octets) : Option Octets :=
  let emLen := (emBits + 7) / 8
  let hLen := h.hLen
  let sLen := salt.length
  let mHash := h.hash M
  if emLen < hLen + sLen + 2 then none else
  let M' := List.replicate 8 0 ++ mHash ++ salt
  let H := h.hash M'
  let PS := List.replicate (emLen - sLen - hLen - 2) 0
  let DB := PS ++ [0x01] ++ salt
  let dbMask := MGF1 h H (emLen - hLen - 1)
  let maskedDB := clearLeftmost (8 * emLen - emBits) (xorOctets DB dbMask)
  some (maskedDB ++ H ++ [0xbc])

/-- §9.1.2 EMSA-PSS-VERIFY(M, EM, emBits) with salt length `sLen`, step by step; `true` is
"consistent". `EM` must have `emLen = ⌈emBits/8⌉` octets (it is `I2OSP(m, emLen)`). -/
def emsaPssVerify (h : HashAlg) (sLen : Nat) (M EM : Octets) (emBits : Nat) : Bool :=
  let emLen := EM.length
  let hLen := h.hLen
  if emLen ≠ (emBits + 7) / 8 then false else
  -- step 2
  let mHash := h.hash M
  -- step 3
  if emLen < hLen + sLen + 2 then false else
  -- step 4
  if EM.getLast? ≠ some 0xbc then false else
  -- step 5
  let maskedDB := EM.take (emLen - hLen - 1)
  let H := (EM.drop (emLen - hLen - 1)).take hLen
  -- step 6
  if clearLeftmost (8 * emLen - emBits) maskedDB ≠ maskedDB then false else
  -- steps 7–9
  let dbMask := MGF1 h H (emLen - hLen - 1)
  let DB := clearLeftmost (8 * emLen - emBits) (xorOctets maskedDB dbMask)
  -- step 10
  let psLen := emLen - hLen - sLen - 2
  if DB.take psLen ≠ List.replicate psLen 0 ∨ DB.getD psLen 0 ≠ 0x01 then false else
  -- steps 11–14
  let salt := DB.drop (DB.length - sLen)
  let M' := List.replicate 8 0 ++ mHash ++ salt
  decide (H = h.hash M')

/-- §8.1.2 RSASSA-PSS-VERIFY outputs "valid signature" for public key `(n, e)`, message `M`,
signature `S` and salt length `sLen`: `S` has `k` octets (step 1); `m = RSAVP1((n, e), OS2IP(S))`
exists and `EM = I2OSP(m, emLen)` with `emLen = ⌈(modBits − 1)/8⌉` (step 2); and EM is a
correct encoding of `M` (step 3, §9.1.2): `EM = EMSA-PSS-ENCODE(M, modBits − 1)` for some salt
of `sLen` octets. -/
def PssValid (n e : Nat) (h : HashAlg) (sLen : Nat) (M S : Octets) : Prop :=
  let emBits := modBits n - 1
  S.length = octLen n ∧ ∃ m EM salt, RSAVP1 n e (OS2IP S) = some m ∧
    I2OSP m ((emBits + 7) / 8) = some EM ∧ salt.length = sLen ∧ emsaPssEncode h M emBits salt = some EM

/-! ## Facts about the specification itself -/

theorem modBits_spec (n : Nat) (hn : 0 < n) : 2 ^ (modBits n - 1) ≤ n ∧ n < 2 ^ modBits n := by
  unfold modBits
  refine ⟨?_, Nat.lt_log2_self⟩
  simp only [Nat.add_sub_cancel]
  exact Nat.log2_self_le (by omega)

theorem octLen_spec (n : Nat) (hn : 0 < n) : 256 ^ (octLen n - 1) ≤ n ∧ n < 256 ^ octLen n := by
  obtain ⟨h1, h2⟩ := modBits_spec n hn
  have e : (256 : Nat) = 2 ^ 8 := rfl
  unfold octLen
  rw [e, ← Nat.pow_mul, ← Nat.pow_mul]
  constructor
  · exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) h1
  · exact Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))

end LeanTLS.Spec.PKCS1
