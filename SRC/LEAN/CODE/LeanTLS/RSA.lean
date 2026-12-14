import LeanTLS.SHA256
import LeanTLS.SHA512
import LeanTLS.Leak
/-!
# RSA signature verification (RFC 8017): RSASSA-PKCS1-v1_5 and RSASSA-PSS

Public-key operations only (verification), over `Nat` (GMP-backed). `powMod` is also used for
the server's private-key operations (`LeanTLS.Sign`), which blind their inputs first; it is
square-and-multiply with a branch per exponent bit and GMP-backed `Nat` products, so it is
**not constant-time**. `powMod_eq` proves it computes `b ^ e % m`.
-/
namespace LeanTLS.RSA

/-- Hash functions used by TLS / X.509 signatures. -/
inductive Hash where
  | sha256 | sha384 | sha512
  deriving DecidableEq, Repr

def Hash.digest : Hash → ByteArray → ByteArray
  | .sha256, m => SHA256.hash m
  | .sha384, m => SHA512.hash384 m
  | .sha512, m => SHA512.hash512 m

def Hash.len : Hash → Nat
  | .sha256 => 32 | .sha384 => 48 | .sha512 => 64

theorem Hash.digest_size (h : Hash) (m : ByteArray) : (h.digest m).size = h.len := by
  cases h <;> simp [Hash.digest, Hash.len]

/-- `b ^ e mod m` by left-to-right square-and-multiply. -/
def powMod (b e m : Nat) : Nat :=
  (List.range (Nat.log2 e + 1)).reverse.foldl (fun r t =>
    let r := r * r % m
    if e.testBit t then r * b % m else r) (1 % m)

/-- One square-and-multiply step, read top-down: from `b ^ (e / 2^(j+1)) % m` to `b ^ (e / 2^j) % m`. -/
theorem powMod_step (b e m j : Nat) :
    (if e.testBit j then (b ^ (e / 2 ^ (j + 1)) % m) * (b ^ (e / 2 ^ (j + 1)) % m) % m * b % m
     else (b ^ (e / 2 ^ (j + 1)) % m) * (b ^ (e / 2 ^ (j + 1)) % m) % m) = b ^ (e / 2 ^ j) % m := by
  have hq : e / 2 ^ (j + 1) = e / 2 ^ j / 2 := by
    rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
  rw [hq, Nat.testBit_eq_decide_div_mod_eq]
  generalize e / 2 ^ j = a
  have ha : a = a / 2 + a / 2 + a % 2 := by omega
  rw [← Nat.mul_mod, ← Nat.pow_add]
  by_cases h : a % 2 = 1
  · simp only [h, decide_true, ↓reduceIte]
    rw [Nat.mod_mul_mod, ← Nat.pow_succ]
    congr 2; omega
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    congr 2; omega

private theorem powMod_fold (b e m : Nat) : ∀ j : Nat,
    (List.range j).reverse.foldl (fun r t =>
      let r := r * r % m
      if e.testBit t then r * b % m else r) (b ^ (e / 2 ^ j) % m) = b ^ e % m
  | 0 => by simp
  | j + 1 => by
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.foldl_cons]
    rw [powMod_step]
    exact powMod_fold b e m j

/-- `powMod` is modular exponentiation. -/
theorem powMod_eq (b e m : Nat) : powMod b e m = b ^ e % m := by
  unfold powMod
  have h0 : e / 2 ^ (Nat.log2 e + 1) = 0 := Nat.div_eq_of_lt Nat.lt_log2_self
  have := powMod_fold b e m (Nat.log2 e + 1)
  rw [h0, Nat.pow_zero] at this
  exact this

/-! ### Fixed-schedule exponentiation (secret exponents) -/

/-- One step of `powModCT`: square, multiply, and select the product when the exponent bit is
set — arithmetically (`Leak.selN`), so both are always computed and there is no branch. -/
@[inline] def powModStep (b e m : Nat) (r t : Nat) : Nat :=
  let r := r * r % m
  Leak.selN (e.testBit t) (r * b % m) r

/-- The events of one `powModStep`. -/
def powModStepEvs : List Leak.Ev := [.op "square", .op "multiply", .op "select"]

/-- `b ^ e mod m` over the bits of `e`, top down, always multiplying, over a `Tick` monad. -/
def powModCTM {μ : Type → Type} [Monad μ] [Leak.Tick μ] (b e m : Nat) : μ Nat :=
  Leak.loop powModStepEvs (List.range (Nat.log2 e + 1)).reverse (powModStep b e m) (1 % m)

/-- `b ^ e mod m` with a fixed schedule: `powModCTM` in `Id`. Used for private exponents. -/
def powModCT (b e m : Nat) : Nat := Id.run (powModCTM b e m)

/-- `powModCT` is `powMod`, hence modular exponentiation (`powModCT_eq_pow`). -/
theorem powModCT_eq (b e m : Nat) : powModCT b e m = powMod b e m := by
  simp only [powModCT, powModCTM, Leak.loop_id, powMod]
  congr 1
  funext r t
  simp only [powModStep, Leak.selN_eq]

theorem powModCT_eq_pow (b e m : Nat) : powModCT b e m = b ^ e % m := by
  rw [powModCT_eq, powMod_eq]

/-- **Constant trace** (model of `LeanTLS.Leak`): `powModCT` reports square, multiply, select
once per bit of `e` — the same for all exponents of the same bit length and every base and
modulus. Not modelled: GMP operand sizes. -/
theorem powModCT_trace (b e m : Nat) :
    Leak.trace (powModCTM (μ := Leak.Rec) b e m) =
      (List.replicate (Nat.log2 e + 1) powModStepEvs).flatten := by
  simp [powModCTM, Leak.trace]

theorem powModCT_trace_eq (b e m b' e' m' : Nat) (h : Nat.log2 e = Nat.log2 e') :
    Leak.trace (powModCTM (μ := Leak.Rec) b e m) = Leak.trace (powModCTM (μ := Leak.Rec) b' e' m') := by
  rw [powModCT_trace, powModCT_trace, h]

structure PublicKey where
  n : Nat
  e : Nat
  deriving DecidableEq, Repr

/-- Modulus length in bytes. -/
def PublicKey.k (pk : PublicKey) : Nat := (Nat.log2 pk.n + 8) / 8

/-- RSAVP1: `s ^ e mod n`, after the range check `s < n`. -/
def vp1 (pk : PublicKey) (sig : ByteArray) : Option Nat :=
  let s := decodeBE sig
  if sig.size == pk.k && s < pk.n then some (powMod s pk.e pk.n) else none

/-- ASN.1 DigestInfo prefixes (RFC 8017 §9.2, note 1). -/
def digestInfoPrefix : Hash → ByteArray
  | .sha256 => ofHex "3031300d060960864801650304020105000420"
  | .sha384 => ofHex "3041300d060960864801650304020205000430"
  | .sha512 => ofHex "3051300d060960864801650304020305000440"

/-- EMSA-PKCS1-v1_5 encoding: `00 01 FF…FF 00 ‖ DigestInfo`. -/
def emsaPkcs1 (h : Hash) (msg : ByteArray) (k : Nat) : Option ByteArray :=
  let t := digestInfoPrefix h ++ h.digest msg
  if k < t.size + 11 then none
  else some (ofHex "0001" ++ mapBytes (fun _ => 0xff) (zeros (k - t.size - 3)) ++ u8 0 ++ t)

def verifyPkcs1 (pk : PublicKey) (h : Hash) (msg sig : ByteArray) : Bool :=
  match vp1 pk sig, emsaPkcs1 h msg pk.k with
  | some m, some em => beN pk.k m == em
  | _, _ => false

/-- MGF1 mask generation (RFC 8017 §B.2.1). -/
def mgf1 (h : Hash) (seed : ByteArray) (len : Nat) : ByteArray :=
  let blocks := (len + h.len - 1) / h.len
  ((List.range blocks).foldl (fun acc c => acc ++ h.digest (seed ++ beN 4 c)) ByteArray.empty).extract 0 len

/-- EMSA-PSS-VERIFY (RFC 8017 §9.1.2) of the encoded message `em` (of `⌈emBits/8⌉` octets) with
salt length `sLen`. -/
def emsaPssVerify (h : Hash) (sLen emBits : Nat) (msg em : ByteArray) : Bool :=
  let emLen := em.size
  let hLen := h.len
  if emLen < hLen + sLen + 2 then false else
  if byteAt em (emLen - 1) != 0xbc then false else
  let maskedDB := em.extract 0 (emLen - hLen - 1)
  let hh := em.extract (emLen - hLen - 1) (emLen - 1)
  let topBits := 8 * emLen - emBits
  let topMask : UInt8 := (0xff : UInt8) >>> topBits.toUInt8
  if topBits > 0 && (byteAt maskedDB 0 &&& ~~~topMask) != 0 then false else
  let db := xorWith maskedDB (mgf1 h hh (emLen - hLen - 1))
  let db := db.set! 0 (byteAt db 0 &&& topMask)
  let psLen := emLen - hLen - sLen - 2
  if (List.range psLen).any (fun i => byteAt db i != 0) || byteAt db psLen != 1 then false else
  let salt := db.extract (db.size - sLen) db.size
  let h' := h.digest (zeros 8 ++ h.digest msg ++ salt)
  ctEq hh h'

/-- RSASSA-PSS verification (RFC 8017 §8.1.2) with salt length `sLen`: RSAVP1, I2OSP to
`emLen = ⌈(modBits − 1)/8⌉` octets, EMSA-PSS-VERIFY with `emBits = modBits − 1`. -/
def verifyPssSalt (pk : PublicKey) (h : Hash) (sLen : Nat) (msg sig : ByteArray) : Bool :=
  match vp1 pk sig with
  | none => false
  | some m =>
    let modBits := Nat.log2 pk.n + 1
    let emBits := modBits - 1
    let emLen := (emBits + 7) / 8
    if m ≥ 2 ^ (8 * emLen) then false else
    emsaPssVerify h sLen emBits msg (beN emLen m)

/-- EMSA-PSS verification with salt length = hash length (as TLS 1.3 requires for
    CertificateVerify, RFC 8446 §4.2.3). -/
def verifyPss (pk : PublicKey) (h : Hash) (msg sig : ByteArray) : Bool :=
  verifyPssSalt pk h h.len msg sig

end LeanTLS.RSA
