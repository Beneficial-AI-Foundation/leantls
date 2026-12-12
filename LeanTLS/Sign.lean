import LeanTLS.X509
import LeanTLS.Der.PrivKey
import LeanTLS.HKDF
import LeanTLS.CT.P256
import LeanTLS.Der.Sec1
/-!
# Signing: ECDSA P-256 (RFC 6979 nonces), RSA-PSS, and private keys from PEM

What a TLS *server* needs to prove possession of its certificate key in CertificateVerify.

* ECDSA nonces are deterministic (RFC 6979 §3.2, HMAC-SHA-256), so signing needs no randomness
  and is a pure function that specs can check against the RFC's vectors.
* RSA-PSS takes its salt as an argument (the IO layer passes fresh random bytes).
* Loading a key checks that it is a consistent key pair (`PrivKey.KeyOk`), that its public half
  is the certificate's key, and that a test signature verifies (`PrivKey.matches`).
* `certVerify` checks every signature it makes with the LeanTLS's own verifier (`X509.verifyCertificateVerify`, the one the client uses) before returning it
  (`certVerify_verifies`), so the server never sends a CertificateVerify a client would reject,
  and a faulty computation is not sent out.

## Side channels

Lean cannot state or prove timing, so this is what the code does, not a guarantee:
* ECDSA: the nonce multiplication `k·G` uses `EC.Curve.smulFixed` (`c.bits` = 256 iterations for
  every `k`, one doubling and one addition each, arithmetic selects), proved to return the same
  point as the old variable-time loop (`EC.Curve.smulFixed_eq_smul`). The nonce inverse
  `k⁻¹ mod n` is computed on a blinded value `k·b` (`invBlinded`).
* RSA: the private exponentiation runs on a blinded base `u·m` (`blindedPow`), with `u` derived
  from the private key and the per-signature salt, so the attacker does not know the value being
  exponentiated.
* Both are proved to return exactly what the unblinded code returned (`ecdsaSign_eq_ref`,
  `pssSign_eq_ref`).
* RSA private exponentiations use `RSA.powModCT` (square, multiply, arithmetic select for every
  bit of `d`; `RSA.powModCT_eq_pow`), not the square-and-multiply `RSA.powMod` that branches on
  each exponent bit.
* In the operation-trace model of `LeanTLS.Leak`, proved: `EC.Curve.smulFixed_trace` (the trace
  of `k·G` is the same for every `k`), `RSA.powModCT_trace_eq` (the same for every exponent of
  the same bit length), `X25519.ladderXZ_trace`; `EC.Curve.smul_not_constant_trace` shows the
  variable-time `smul` fails the model.
* What remains outside the model: `Nat` arithmetic is GMP-backed and variable-time in operand
  size; `EC.Curve.double`/`add` keep their branches for exceptional points (counted as one
  operation each). Measured by an independent review: `smulFixed`'s time still falls by about
  0.7 µs per leading zero bit of the nonce. The nonce is not blinded with a multiple of `n`
  (keeping `ecdsaSign_eq_ref` would need the group law, not proved here). These remove the
  largest leaks (nonce bit length in the iteration count, skipped additions, exponent-bit
  branches, unblinded exponentiation of attacker-known values), not all of them.
-/
namespace LeanTLS.Sign
open LeanTLS ASN1

/-! ## ECDSA -/

/-- `bits2int` (RFC 6979 §2.3.2): the leftmost `qlen` bits of `b` as an integer. -/
def bits2int (c : EC.Curve) (b : ByteArray) : Nat :=
  let qlen := Nat.log2 c.n + 1
  let v := decodeBE b
  if 8 * b.size > qlen then v >>> (8 * b.size - qlen) else v

/-- Concatenate HMAC outputs `V = HMAC_K(V)` until `len` bytes are collected. -/
def genT (k : ByteArray) : Nat → ByteArray → ByteArray → Nat → ByteArray × ByteArray
  | 0, v, t, _ => (t, v)
  | fuel + 1, v, t, len =>
    if t.size ≥ len then (t, v) else
    let v := hmac k v
    genT k fuel v (t ++ v) len

/-- Candidate loop of RFC 6979 §3.2 step h. -/
def nonceLoop (c : EC.Curve) : Nat → ByteArray → ByteArray → Option Nat
  | 0, _, _ => none
  | fuel + 1, k, v =>
    let (t, v) := genT k 8 v ByteArray.empty c.len
    let cand := bits2int c t
    if 1 ≤ cand && cand < c.n then some cand
    else
      let k := hmac k (v ++ u8 0)
      nonceLoop c fuel k (hmac k v)

/-- RFC 6979 deterministic nonce for private key `x` and message hash `h1` (HMAC-SHA-256). -/
def rfc6979 (c : EC.Curve) (x : Nat) (h1 : ByteArray) : Option Nat :=
  let xo := beN c.len x
  let ho := beN c.len (bits2int c h1 % c.n)
  let v := mapBytes (fun _ => 1) (zeros 32)
  let k := zeros 32
  let k := hmac k (v ++ u8 0 ++ xo ++ ho)
  let v := hmac k v
  let k := hmac k (v ++ u8 1 ++ xo ++ ho)
  let v := hmac k v
  nonceLoop c 32 k v

theorem nonceLoop_lt (c : EC.Curve) : ∀ (fuel : Nat) (k v : ByteArray) (cand : Nat),
    nonceLoop c fuel k v = some cand → 1 ≤ cand ∧ cand < c.n
  | 0, _, _, _, h => by simp [nonceLoop] at h
  | fuel + 1, k, v, cand, h => by
    unfold nonceLoop at h
    simp only at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc
    · exact nonceLoop_lt c fuel _ _ cand h

/-- RFC 6979 nonces are in `[1, n-1]`. -/
theorem rfc6979_lt (c : EC.Curve) (x : Nat) (h1 : ByteArray) (k : Nat) (h : rfc6979 c x h1 = some k) :
    1 ≤ k ∧ k < c.n :=
  nonceLoop_lt c 32 _ _ k h

/-- The unblinded, variable-time ECDSA signer that LeanTLS used before (reference for
`ecdsaSign_eq_ref`; not used at runtime). -/
def ecdsaSignRef (c : EC.Curve) (d : Nat) (digest : ByteArray) : Option (Nat × Nat) := do
  let k ← rfc6979 c d digest
  let (x, _) ← c.toAffine (c.smul k c.G)
  let r := x % c.n
  let e := bits2int c digest
  let s := RSA.powMod k (c.n - 2) c.n * ((e + r * d) % c.n) % c.n
  if r == 0 || s == 0 then none else some (r, s)

/-- `x · z` cancels a factor `y` when `y · z ≡ 1`: the unblinding step. -/
theorem unblind (n x y z : Nat) (h : y % n * z % n = 1) : y * x % n * z % n = x % n := by
  rw [Nat.mod_mul_mod] at h
  rw [Nat.mod_mul_mod, show y * x * z = x * (y * z) by rw [Nat.mul_comm y x, Nat.mul_assoc],
    Nat.mul_mod, h, Nat.mul_one, Nat.mod_mod]

/-- `k^(n-2) mod n` (the nonce inverse for prime `n`) computed on the blinded value `k·b`:
`(k·b)^(n-2) · b`. The check `b^(n-2)·b ≡ 1` always holds for prime `n` and `b ≠ 0`; if it ever
failed the unblinded value is returned. `invBlinded_eq` proves the result never changes. -/
def invBlinded (n k b : Nat) : Nat :=
  let t := RSA.powMod b (n - 2) n
  if t * b % n == 1 then RSA.powMod (k * b % n) (n - 2) n * b % n
  else RSA.powMod k (n - 2) n

theorem invBlinded_eq (n k b : Nat) : invBlinded n k b = RSA.powMod k (n - 2) n := by
  unfold invBlinded
  simp only [RSA.powMod_eq]
  split
  · rename_i h
    simp only [beq_iff_eq] at h
    rw [← Nat.pow_mod, Nat.mul_pow, Nat.mul_comm (k ^ (n - 2))]
    exact unblind n _ _ _ h
  · rfl

/-- Secret blinding factor in `[1, n-1]` for the nonce inverse: HMAC keyed with the private key,
so an attacker who knows the message cannot predict it. -/
def nonceBlind (c : EC.Curve) (d k : Nat) (digest : ByteArray) : Nat :=
  decodeBE (hmac (beN c.len d) (ofString "LeanTLS ECDSA nonce blinding" ++ beN c.len k ++ digest))
    % (c.n - 1) + 1

/-- The blinded-inverse ECDSA signer over `Nat` (the previous runtime code; any curve). Equal to
`ecdsaSignRef` (`ecdsaSignNat_eq_ref`); the binaries run it only for curves other than P-256. -/
def ecdsaSignNat (c : EC.Curve) (d : Nat) (digest : ByteArray) : Option (Nat × Nat) := do
  let k ← rfc6979 c d digest
  let (x, _) ← c.toAffine (c.smulFixed k c.G)
  let r := x % c.n
  let e := bits2int c digest
  let s := invBlinded c.n k (nonceBlind c d k digest) * ((e + r * d) % c.n) % c.n
  if r == 0 || s == 0 then none else some (r, s)

theorem ecdsaSignNat_eq_ref (c : EC.Curve) (d : Nat) (digest : ByteArray) :
    ecdsaSignNat c d digest = ecdsaSignRef c d digest := by
  unfold ecdsaSignNat ecdsaSignRef
  cases hk : rfc6979 c d digest with
  | none => rfl
  | some k =>
    have hlt : k < 2 ^ c.bits := Nat.lt_trans (rfc6979_lt c d digest k hk).2 Nat.lt_log2_self
    simp only [Option.bind_eq_bind, Option.bind_some, c.smulFixed_eq_smul k c.G hlt, invBlinded_eq]

/-! ### ECDSA on P-256 with fixed-width digits (what the binaries run)

The nonce never becomes a `Nat`: each RFC 6979 candidate `T` (32 HMAC bytes) becomes digits with
`Machine.pack`, the test `1 ≤ T < n` is a mask (`candOk`), and the loop's accept/reject branch
reads that mask (it reveals only whether a candidate was rejected, which happens with
probability below 2⁻³²; the accepted nonce is independent of it). `k·G` is `CT.p256MulD`,
`r = x mod n` a masked subtraction, `k⁻¹ = k^(n−2) mod n` a public-exponent power in the
Montgomery field of `n`, and `s = k⁻¹(e + r·d)` field products. `r` and `s` (public) leave as
`Nat`. The long-term key `d` (a `Nat` in `PrivKey.ec`) is converted with `Nat` operations
(`beN` for RFC 6979, `d % n` and `digitsOf` for `s`): their time depends on `d` alone. -/

/-- The P-256 group order as a Montgomery field. -/
def FN256 : CT.Field := CT.Field.ofModulus EC.P256.n

theorem FN256_ok : FN256.Ok := CT.Field.okB_ok _ (by decide +kernel)
theorem FN256_n : FN256.n = 8 := by decide +kernel

section CTCode
open CT
variable {m : Type → Type} [Monad m] {W : Type} [Word W] [Machine m W]

/-- All ones iff `1 ≤ val cd < n` (RFC 6979 §3.2 step h.3), by masks. -/
def candOk (cd : List W) : m W := do
  let z ← isZero cd
  let s ← subRow cd (litRow (digitsOf 8 EC.P256.n)) (Word.lit 0)
  let lt ← negMask s.2
  Machine.sel z (Word.lit 0) lt

/-- `(r, s)` on digits from the nonce digits `kd`, the plain digits `xd` of the x-coordinate of
`k·G`, and the public `e` and the key `d`, both reduced mod `n`. -/
def sigM (kd xd : List W) (e d : Nat) : m (List W × List W) := do
  let r ← condSub xd (litRow (digitsOf 8 EC.P256.n))
  let K ← ofPlain FN256 kd
  let KI ← fpow FN256 K (EC.P256.n - 2)
  let R ← ofPlain FN256 r
  let D ← ofPlain FN256 (litRow (digitsOf 8 d))
  let E ← ofPlain FN256 (litRow (digitsOf 8 e))
  let RD ← fmul FN256 R D
  let T ← fadd FN256 E RD
  let S ← fmul FN256 KI T
  let s ← toPlain FN256 S
  pure (r, s)

/-- `sigM` with the key as digits `dd` (already reduced: `val dd < n`), so that no `Nat`
operation touches it (`sigMD_digitsOf`: with the digits of `d` this is `sigM`). -/
def sigMD (kd xd : List W) (e : Nat) (dd : List W) : m (List W × List W) := do
  let r ← condSub xd (litRow (digitsOf 8 EC.P256.n))
  let K ← ofPlain FN256 kd
  let KI ← fpow FN256 K (EC.P256.n - 2)
  let R ← ofPlain FN256 r
  let D ← ofPlain FN256 dd
  let E ← ofPlain FN256 (litRow (digitsOf 8 e))
  let RD ← fmul FN256 R D
  let T ← fadd FN256 E RD
  let S ← fmul FN256 KI T
  let s ← toPlain FN256 S
  pure (r, s)

theorem sigMD_digitsOf (kd xd : List W) (e d : Nat) :
    sigMD kd xd e (litRow (digitsOf 8 d)) = (sigM kd xd e d : m _) := rfl

end CTCode

/-- RFC 6979's candidate loop for P-256, the candidate on digits. -/
def nonceLoopCT : Nat → ByteArray → ByteArray → Option (List UInt32)
  | 0, _, _ => none
  | fuel + 1, k, v =>
    let (t, v) := genT k 8 v ByteArray.empty EC.P256.len
    if t.size = 32 then
      let cd := Id.run (CT.ofBE (CT.bytesW t 32))
      if Id.run (candOk cd) ≠ 0 then some cd
      else
        let k := hmac k (v ++ u8 0)
        nonceLoopCT fuel k (hmac k v)
    else
      let cand := bits2int EC.P256 t
      if 1 ≤ cand && cand < EC.P256.n then some (CT.digitsOf 8 cand)
      else
        let k := hmac k (v ++ u8 0)
        nonceLoopCT fuel k (hmac k v)

/-- RFC 6979 for P-256 with the nonce on digits, from the key octets `xo` (`int2octets(x)`, RFC
6979 §2.3.3: the 32 big-endian octets of the key). The binaries' long-term key is held as these
octets (`PrivKey.ec`), so the key never becomes a `Nat` here. -/
def rfc6979CTo (xo : ByteArray) (h1 : ByteArray) : Option (List UInt32) :=
  let c := EC.P256
  let ho := beN c.len (bits2int c h1 % c.n)
  let v := mapBytes (fun _ => 1) (zeros 32)
  let k := zeros 32
  let k := hmac k (v ++ u8 0 ++ xo ++ ho)
  let v := hmac k v
  let k := hmac k (v ++ u8 1 ++ xo ++ ho)
  let v := hmac k v
  nonceLoopCT 32 k v

/-- RFC 6979 for P-256 with the nonce on digits (`rfc6979CT_eq`). -/
def rfc6979CT (x : Nat) (h1 : ByteArray) : Option (List UInt32) :=
  let c := EC.P256
  let xo := beN c.len x
  let ho := beN c.len (bits2int c h1 % c.n)
  let v := mapBytes (fun _ => 1) (zeros 32)
  let k := zeros 32
  let k := hmac k (v ++ u8 0 ++ xo ++ ho)
  let v := hmac k v
  let k := hmac k (v ++ u8 1 ++ xo ++ ho)
  let v := hmac k v
  nonceLoopCT 32 k v

/-- The P-256 signer after the nonce: `k·G` on digits, then `r` and `s` on digits. -/
def p256Tail (d : Nat) (digest : ByteArray) (kd : List UInt32) : Option (Nat × Nat) :=
  let a := Id.run (CT.p256MulD kd EC.P256.gx EC.P256.gy)
  if a.1 = 0 then
    let e := bits2int EC.P256 digest
    let rs := Id.run (sigM kd a.2.1 (e % EC.P256.n) (d % EC.P256.n))
    let r := CT.val rs.1
    let s := CT.val rs.2
    if r == 0 || s == 0 then none else some (r, s)
  else none

/-- ECDSA on P-256 with the secrets on fixed-width digits. -/
def ecdsaSignP256 (d : Nat) (digest : ByteArray) : Option (Nat × Nat) :=
  (rfc6979CT d digest).bind (p256Tail d digest)

/-- Is `c` P-256 (all parameters)? -/
def isP256 (c : EC.Curve) : Bool :=
  c.p == EC.P256.p && c.a == EC.P256.a && c.b == EC.P256.b && c.n == EC.P256.n &&
    c.gx == EC.P256.gx && c.gy == EC.P256.gy && c.len == EC.P256.len

theorem isP256_eq (c : EC.Curve) (h : isP256 c = true) : c = EC.P256 := by
  obtain ⟨p, a, b, n, gx, gy, len⟩ := c
  simp only [isP256, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7
  rfl

/-- ECDSA signature `(r, s)` of a message digest with private key `d` (SEC1 §4.1.3), nonce from
RFC 6979. `none` only in the negligible cases `r = 0` or `s = 0`. On P-256 (the curve TLS keys
use here) it runs on fixed-width digits (`ecdsaSignP256`); `ecdsaSign_eq_ref` proves the result
is exactly that of `ecdsaSignRef` for every curve. -/
def ecdsaSign (c : EC.Curve) (d : Nat) (digest : ByteArray) : Option (Nat × Nat) :=
  if isP256 c then ecdsaSignP256 d digest else ecdsaSignNat c d digest

/-! #### Proofs: the P-256 signer is `ecdsaSignRef` -/

section CTSpecs
open CT
variable {m : Type → Type} [Monad m] [Leak.Tick m] [CT.Run m]

theorem P256_n_lt : EC.P256.n < 4294967296 ^ 8 := by decide +kernel

theorem candOk_spec (cd : List UInt32) (hl : cd.length = 8) :
    Run.run (candOk cd : m _) = maskOf (decide (1 ≤ val cd ∧ val cd < EC.P256.n)) := by
  obtain ⟨hs, hb⟩ := subRow_spec (m := m) cd (litRow (digitsOf 8 EC.P256.n)) 0
    (by simp [digitsOf_len, hl]) (by decide)
  have hq : val (litRow (digitsOf 8 EC.P256.n) : List UInt32) = EC.P256.n := by
    rw [litRow_u32, val_digitsOf, Nat.mod_eq_of_lt P256_n_lt]
  rw [hq, hl, UInt32.toNat_zero, Nat.add_zero] at hs
  have hv := val_lt (Run.run (subRow cd (litRow (digitsOf 8 EC.P256.n)) 0 : m _)).1
  rw [subRow_len, hl] at hv
  have hc := val_lt cd
  rw [hl] at hc
  have e8 : (4294967296 : Nat) ^ 8 =
      115792089237316195423570985008687907853269984665640564039457584007913129639936 := rfl
  rw [e8] at hs hv hc
  have hn := P256_n_lt
  rw [e8] at hn
  have key : (Run.run (subRow cd (litRow (digitsOf 8 EC.P256.n)) 0 : m _)).2.toNat = 1 ↔
      val cd < EC.P256.n := by
    constructor
    · intro h; rw [h] at hs; omega
    · intro h
      rcases (show (Run.run (subRow cd (litRow (digitsOf 8 EC.P256.n)) 0 : m _)).2.toNat = 0 ∨
          (Run.run (subRow cd (litRow (digitsOf 8 EC.P256.n)) 0 : m _)).2.toNat = 1 by omega) with h0 | h1
      · rw [h0] at hs; omega
      · exact h1
  simp only [candOk, Run.run_bind, isZero_spec, run_sel, lit_u32, selW_mask]
  rw [negMask_spec _ hb]
  simp only [key]
  by_cases hz : val cd = 0
  · simp [hz, maskOf]
  · have : (1 ≤ val cd) := by omega
    simp [hz, this]

theorem genT_size (k v : ByteArray) : (genT k 8 v ByteArray.empty EC.P256.len).1.size = 32 := by
  simp [genT, EC.P256, hmac_size]

theorem bits2int_32 (t : ByteArray) (h : t.size = 32) : bits2int EC.P256 t = decodeBE t := by
  have hq : Nat.log2 EC.P256.n + 1 = 256 := EC.p256_bits
  simp only [bits2int, hq, h]
  rfl

theorem ofBE_spec (t : ByteArray) (h : t.size = 32) :
    (Id.run (ofBE (bytesW t 32))).length = 8 ∧ val (Id.run (ofBE (bytesW t 32))) = decodeBE t := by
  have hb : Bytes (bytesW t 32).reverse := fun x hx => bytesW_bytes t 32 x (List.mem_reverse.mp hx)
  obtain ⟨l, v⟩ := packLE_spec (m := Id) 8 (bytesW t 32).reverse (by simp [bytesW]) hb
  exact ⟨l, by rw [run_id] at v; rw [ofBE, v, ← decodeBE_leVal t 32 h]⟩

theorem maskOf_ne_zero (b : Bool) : (maskOf b ≠ 0) ↔ b = true := by cases b <;> decide

theorem nonceLoopCT_eq : ∀ (fuel : Nat) (k v : ByteArray),
    (nonceLoopCT fuel k v).map val = nonceLoop EC.P256 fuel k v ∧
    ∀ kd, nonceLoopCT fuel k v = some kd → kd.length = 8
  | 0, _, _ => ⟨rfl, fun _ h => by simp [nonceLoopCT] at h⟩
  | fuel + 1, k, v => by
    rcases hg : genT k 8 v ByteArray.empty EC.P256.len with ⟨t, v'⟩
    have ih := nonceLoopCT_eq fuel (hmac k (v' ++ u8 0)) (hmac (hmac k (v' ++ u8 0)) v')
    simp only [nonceLoopCT, nonceLoop, hg]
    by_cases hs : t.size = 32
    · obtain ⟨l, vl⟩ := ofBE_spec t hs
      have hc := candOk_spec (m := Id) _ l
      rw [run_id] at hc
      simp only [hs, ↓reduceIte, hc, maskOf_ne_zero, decide_eq_true_eq, bits2int_32 t hs, ← vl,
        Bool.and_eq_true]
      by_cases hok : 1 ≤ val (Id.run (ofBE (bytesW t 32))) ∧ val (Id.run (ofBE (bytesW t 32))) < EC.P256.n
      · simp only [hok, and_self, ↓reduceIte, Option.map_some, true_and]
        exact fun kd h => by cases h; exact l
      · simp only [hok, ↓reduceIte]
        exact ih
    · simp only [hs, ↓reduceIte]
      split
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        refine ⟨?_, fun kd h => by cases h; exact digitsOf_len _ _⟩
        simp only [Option.map_some, val_digitsOf]
        rw [Nat.mod_eq_of_lt (Nat.lt_trans hc.2 P256_n_lt)]
      · exact ih

theorem rfc6979CTo_beN (x : Nat) (h1 : ByteArray) :
    rfc6979CTo (beN EC.P256.len x) h1 = rfc6979CT x h1 := rfl

theorem rfc6979CT_eq (x : Nat) (h1 : ByteArray) :
    (rfc6979CT x h1).map val = rfc6979 EC.P256 x h1 ∧
    ∀ kd, rfc6979CT x h1 = some kd → kd.length = 8 :=
  nonceLoopCT_eq 32 _ _

theorem sigM_spec (kd xd : List UInt32) (e d : Nat) (hk : kd.length = 8) (hkv : val kd < EC.P256.n)
    (hx : xd.length = 8) (hxv : val xd < EC.P256.p) (he : e < EC.P256.n) (hd : d < EC.P256.n) :
    val (Run.run (sigM kd xd e d : m _)).1 = val xd % EC.P256.n ∧
    val (Run.run (sigM kd xd e d : m _)).2 =
      val kd ^ (EC.P256.n - 2) % EC.P256.n * ((e + val xd % EC.P256.n * d) % EC.P256.n) % EC.P256.n := by
  have hF := FN256_ok
  have hpn : EC.P256.p < 2 * EC.P256.n := by decide +kernel
  have wf : ∀ x, x < EC.P256.n → FN256.WF (digitsOf 8 x) ∧ val (digitsOf 8 x) = x := by
    intro x hx
    have : val (digitsOf 8 x) = x := by
      rw [val_digitsOf]; exact Nat.mod_eq_of_lt (Nat.lt_trans hx P256_n_lt)
    exact ⟨⟨by rw [digitsOf_len, FN256_n], by rw [this]; exact hx⟩, this⟩
  obtain ⟨cl, cv⟩ := condSub_spec (m := m) xd (litRow (digitsOf 8 EC.P256.n)) (by simp [digitsOf_len, hx])
  simp only [litRow_u32, val_digitsOf, Nat.mod_eq_of_lt P256_n_lt] at cv cl
  have hr : val (Run.run (condSub xd (digitsOf 8 EC.P256.n) : m _)) = val xd % EC.P256.n := by
    rw [cv]; split
    · exact (Nat.mod_eq_of_lt (by assumption)).symm
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  have wK : FN256.WF kd := ⟨by rw [hk, FN256_n], hkv⟩
  have wR : FN256.WF (Run.run (condSub xd (digitsOf 8 EC.P256.n) : m _)) :=
    ⟨by rw [cl, hx, FN256_n], by rw [hr]; exact Nat.mod_lt _ (by decide)⟩
  obtain ⟨wD, vD⟩ := wf d hd
  obtain ⟨wE, vE⟩ := wf e he
  simp only [sigM, Run.run_bind, Run.run_pure, litRow_u32]
  refine ⟨hr, ?_⟩
  obtain ⟨w1, v1⟩ := ofPlain_spec (m := m) FN256 hF kd wK
  obtain ⟨w2, v2⟩ := fpow_spec (m := m) FN256 hF _ w1 (EC.P256.n - 2)
  obtain ⟨w3, v3⟩ := ofPlain_spec (m := m) FN256 hF _ wR
  obtain ⟨w4, v4⟩ := ofPlain_spec (m := m) FN256 hF _ wD
  obtain ⟨w5, v5⟩ := ofPlain_spec (m := m) FN256 hF _ wE
  obtain ⟨w6, v6⟩ := fmul_spec (m := m) FN256 hF _ _ w3 w4
  obtain ⟨w7, v7⟩ := fadd_spec (m := m) FN256 hF _ _ w5 w6
  obtain ⟨w8, v8⟩ := fmul_spec (m := m) FN256 hF _ _ w2 w7
  obtain ⟨-, v9⟩ := toPlain_spec (m := m) FN256 hF _ w8
  rw [v9, v8, v7, v6, v5, v4, v3, v2, v1, vD, vE, hr]
  show _ = _ % EC.P256.n * _ % EC.P256.n
  rw [Nat.add_mod_mod]
  rfl

/-! #### Events of the P-256 signer's secret arithmetic -/

/-- The events of `sigM` (the same for every nonce, `x`, key and digest). -/
noncomputable def sigEvs : List Leak.Ev :=
  (sigM (m := Leak.Rec) (List.replicate 8 (0 : UInt32)) (List.replicate 8 (0 : UInt32)) 0 0).evs

set_option maxRecDepth 100000 in
theorem sigM_evs (kd xd : List UInt32) (e d : Nat) (hk : kd.length = 8) (hx : xd.length = 8) :
    (sigM kd xd e d : Leak.Rec _).evs = sigEvs := by
  have key : ∀ (kd xd : List UInt32) (e d : Nat), kd.length = 8 → xd.length = 8 →
      (sigM kd xd e d : Leak.Rec _).evs = (sigM (m := Leak.Rec) (List.replicate 8 (0 : UInt32))
        (List.replicate 8 (0 : UInt32)) 0 0).evs := by
    intro kd xd e d hk hx
    have c1 := condSub_len (m := Leak.Rec) xd (litRow (digitsOf 8 EC.P256.n))
    have c2 := condSub_len (m := Leak.Rec) (List.replicate 8 (0 : UInt32)) (litRow (digitsOf 8 EC.P256.n))
    simp only [run_rec, litRow_u32, List.length_replicate] at c1 c2
    simp only [sigM, ofPlain, toPlain, Rec.bind_evs', Rec.bind_val', Rec.pure_evs', condSub_evs,
      fmul_evs, fpow_evs, fadd_evs, r_mul_len, fpow_len, litRow_u32, c1, c2, hk, hx,
      List.length_replicate, digitsOf_len]
  rw [sigEvs, key _ _ _ _ hk hx]

/-- The events of the candidate test (the same for every 8-digit candidate). -/
theorem candOk_evs (cd : List UInt32) (h : cd.length = 8) :
    (candOk cd : Leak.Rec _).evs = isZeroEvs 8 ++ (List.replicate 8 (.op "sbb") ++ [.op "sbb", .op "sel"]) := by
  simp only [candOk, Rec.bind_evs', Rec.bind_val', isZero_evs, subRow_evs, negMask_evs, evs_sel, h,
    List.append_nil, List.cons_append, List.nil_append, List.append_assoc, List.singleton_append]

end CTSpecs

theorem toAffine_fst_lt (c : EC.Curve) (hc : 0 < c.p) (q : EC.Curve.Jac) (x y : Nat)
    (h : c.toAffine q = some (x, y)) : x < c.p := by
  obtain ⟨a, b, z⟩ := q
  by_cases hz : (z % c.p == 0) = true
  · simp [EC.Curve.toAffine, hz] at h
  · simp only [EC.Curve.toAffine, hz, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq] at h
    rw [← h.1]
    exact Nat.mod_lt _ hc

/-- The reference signer after the nonce (`ecdsaSignRef_tail`). -/
def refFin (c : EC.Curve) (d : Nat) (digest : ByteArray) (k : Nat) (xy : Nat × Nat) :
    Option (Nat × Nat) :=
  let r := xy.1 % c.n
  let e := bits2int c digest
  let s := RSA.powMod k (c.n - 2) c.n * ((e + r * d) % c.n) % c.n
  if r == 0 || s == 0 then none else some (r, s)

def refTail (c : EC.Curve) (d : Nat) (digest : ByteArray) (k : Nat) : Option (Nat × Nat) :=
  (c.toAffine (c.smul k c.G)).bind (refFin c d digest k)

theorem ecdsaSignRef_tail (c : EC.Curve) (d : Nat) (digest : ByteArray) :
    ecdsaSignRef c d digest = (rfc6979 c d digest).bind (refTail c d digest) := rfl

/-! The kernel would unfold the signers to check `(some a).bind f` against `f a` by
definitional unfolding; these generic forms keep the proofs propositional. -/
theorem obind_some {α β : Type} (a : α) (f : α → Option β) : (some a).bind f = f a := rfl
theorem obind_none {α β : Type} (f : α → Option β) : (none : Option α).bind f = none := rfl

/-- **What the P-256 signer computes after the nonce, spelled out** (`rfl`): `k·G` with
`CT.p256MulD`, `r` and `s` with `sigM`, on digits; only the public `r` and `s` become `Nat`. A
signer changed to compute on `Nat` (even one returning the same signature, which
`ecdsaSignP256_eq` would accept) breaks this statement. -/
theorem p256Tail_def (d : Nat) (digest : ByteArray) (kd : List UInt32) :
    p256Tail d digest kd =
      (if (Id.run (CT.p256MulD kd EC.P256.gx EC.P256.gy)).1 = 0 then
        (if CT.val (Id.run (sigM kd (Id.run (CT.p256MulD kd EC.P256.gx EC.P256.gy)).2.1
              (bits2int EC.P256 digest % EC.P256.n) (d % EC.P256.n))).1 == 0 ||
            CT.val (Id.run (sigM kd (Id.run (CT.p256MulD kd EC.P256.gx EC.P256.gy)).2.1
              (bits2int EC.P256 digest % EC.P256.n) (d % EC.P256.n))).2 == 0 then none
         else some (CT.val (Id.run (sigM kd (Id.run (CT.p256MulD kd EC.P256.gx EC.P256.gy)).2.1
              (bits2int EC.P256 digest % EC.P256.n) (d % EC.P256.n))).1,
            CT.val (Id.run (sigM kd (Id.run (CT.p256MulD kd EC.P256.gx EC.P256.gy)).2.1
              (bits2int EC.P256 digest % EC.P256.n) (d % EC.P256.n))).2))
      else none) := rfl

theorem P256_n_lt256 : EC.P256.n < 2 ^ 256 := by decide +kernel
theorem P256_gx_lt : EC.P256.gx < EC.P256.p := by decide +kernel
theorem P256_gy_lt : EC.P256.gy < EC.P256.p := by decide +kernel
theorem P256_n_pos : 0 < EC.P256.n := by decide +kernel

theorem p256Tail_eq (d : Nat) (digest : ByteArray) (kd : List UInt32) (hlen : kd.length = 8)
    (hlt : 1 ≤ CT.val kd ∧ CT.val kd < EC.P256.n) :
    p256Tail d digest kd = refTail EC.P256 d digest (CT.val kd) := by
  have h256 : CT.val kd < 2 ^ EC.P256.bits := by
    rw [EC.p256_bits]; exact Nat.lt_trans hlt.2 P256_n_lt256
  unfold p256Tail refTail
  rw [← EC.P256.smulFixed_eq_smul _ _ h256, CT.P256_G]
  obtain ⟨h1, h2, h3, h4⟩ := CT.p256MulD_spec (m := Id) kd EC.P256.gx EC.P256.gy P256_gx_lt P256_gy_lt
  rw [CT.run_id] at h1 h2 h3 h4
  dsimp only
  rw [h1, h4]
  have hxlt := fun x y h => toAffine_fst_lt EC.P256 (by decide)
    (EC.P256.smulFixed (CT.val kd) (EC.P256.gx, EC.P256.gy, 1)) x y h
  rw [h4] at hxlt
  generalize (EC.P256.smulFixed (CT.val kd) (EC.P256.gx, EC.P256.gy, 1)).2.2 = Z at hxlt
  by_cases hz : Z = 0
  · have hm : CT.maskOf (Z == 0) ≠ 0 := by rw [hz]; decide
    rw [if_neg hm, if_pos (by simp [hz]), obind_none]
  · have hm : CT.maskOf (Z == 0) = 0 := by simp [hz, CT.maskOf]
    have hb : ¬ (Z == 0) = true := by simpa using hz
    rw [if_pos hm, if_neg hb, obind_some]
    rw [if_neg hb] at hxlt
    have hxv := hxlt _ _ rfl
    obtain ⟨s1, s2⟩ := sigM_spec (m := Id) kd
      (Id.run (CT.p256MulD kd EC.P256.gx EC.P256.gy)).2.1 _ _ hlen hlt.2 h2 hxv
      (Nat.mod_lt _ P256_n_pos) (Nat.mod_lt _ P256_n_pos)
    rw [CT.run_id] at s1 s2
    unfold refFin
    dsimp only
    rw [s1, s2, RSA.powMod_eq]
    have e1 : (bits2int EC.P256 digest % EC.P256.n +
        CT.val (Id.run (CT.p256MulD kd EC.P256.gx EC.P256.gy)).2.1 % EC.P256.n * (d % EC.P256.n)) % EC.P256.n =
        (bits2int EC.P256 digest +
        CT.val (Id.run (CT.p256MulD kd EC.P256.gx EC.P256.gy)).2.1 % EC.P256.n * d) % EC.P256.n := by
      rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod_mod, ← Nat.add_mod]
    rw [e1]

set_option maxRecDepth 100000 in
/-- **The P-256 signer the binaries run returns `ecdsaSignRef`'s signature**, for every key and
digest. -/
theorem ecdsaSignP256_eq (d : Nat) (digest : ByteArray) :
    ecdsaSignP256 d digest = ecdsaSignRef EC.P256 d digest := by
  obtain ⟨hr, hl⟩ := rfc6979CT_eq d digest
  rw [ecdsaSignRef_tail, ecdsaSignP256, ← hr]
  cases hk : rfc6979CT d digest with
  | none => rw [Option.map_none, obind_none, obind_none]
  | some kd =>
    rw [hk] at hr
    rw [Option.map_some, obind_some, obind_some]
    exact p256Tail_eq d digest kd (hl kd hk) (rfc6979_lt EC.P256 d digest (CT.val kd) hr.symm)

/-- **The signer multiplies the nonce in fixed time and agrees with the old code**: for every
curve, key and digest, `ecdsaSign` returns exactly what the previous runtime signer (the body
below: `smulFixed`, blinded inverse) returned. Before this change the statement held by `rfl`;
now `ecdsaSign` runs on fixed-width digits for P-256 (`ecdsaSignP256`), and the equality is a
theorem (`ecdsaSignP256_eq`, `ecdsaSignNat_eq_ref`). -/
theorem ecdsaSign_def (c : EC.Curve) (d : Nat) (digest : ByteArray) :
    ecdsaSign c d digest = (do
      let k ← rfc6979 c d digest
      let (x, _) ← c.toAffine (c.smulFixed k c.G)
      let r := x % c.n
      let e := bits2int c digest
      let s := invBlinded c.n k (nonceBlind c d k digest) * ((e + r * d) % c.n) % c.n
      if r == 0 || s == 0 then none else some (r, s)) := by
  show ecdsaSign c d digest = ecdsaSignNat c d digest
  unfold ecdsaSign
  split
  · rename_i h
    have hc := isP256_eq c h
    subst hc
    rw [ecdsaSignP256_eq, ecdsaSignNat_eq_ref]
  · rfl

theorem isP256_P256 : isP256 EC.P256 = true := by decide +kernel

/-- **On P-256 the signer is the digit signer** (`ecdsaSignP256`, `p256Tail_def`). -/
theorem ecdsaSign_P256 (d : Nat) (digest : ByteArray) :
    ecdsaSign EC.P256 d digest = ecdsaSignP256 d digest := by
  unfold ecdsaSign
  rw [if_pos isP256_P256]

/-- **Side-channel hardening changes nothing functionally**: for every curve, key and digest,
the hardened signer returns exactly what the old variable-time signer returned. -/
theorem ecdsaSign_eq_ref (c : EC.Curve) (d : Nat) (digest : ByteArray) :
    ecdsaSign c d digest = ecdsaSignRef c d digest := by
  rw [ecdsaSign_def]
  exact ecdsaSignNat_eq_ref c d digest

/-! ### The long-term P-256 key as octets and digits (what the server holds and signs with)

The server's P-256 key is kept as the 32 big-endian octets of the scalar (`PrivKey.ec`), exactly
as the key file carries them (SEC 1 `privateKey OCTET STRING`). Its digits come from the octets
with word operations (`keyDigits`, `CT.ofBE`); the range check `1 ≤ d < n` is a mask
(`candOk`); `d·G` is `CT.p256PubOfDigits`; RFC 6979 takes the octets as `int2octets(x)`
(`rfc6979CTo`); and `s = k⁻¹(e + r·d)` takes the digits (`sigMD`). No `Nat` operation touches
the key after loading. `ecdsaSignKey_eq`: the result is `ecdsaSignP256`'s, hence
`ecdsaSignRef`'s. -/

/-- The digits of a key held as 32 big-endian octets. -/
def keyDigits (sk : ByteArray) : List UInt32 := Id.run (CT.ofBE (CT.bytesW sk 32))

theorem keyDigits_spec (sk : ByteArray) (h : sk.size = 32) :
    (keyDigits sk).length = 8 ∧ CT.val (keyDigits sk) = decodeBE sk := ofBE_spec sk h

theorem keyDigits_eq (sk : ByteArray) (h : sk.size = 32) :
    keyDigits sk = CT.digitsOf 8 (decodeBE sk) := by
  obtain ⟨l, v⟩ := keyDigits_spec sk h
  have hlt := CT.val_lt (keyDigits sk)
  rw [l, v] at hlt
  apply CT.val_inj _ _ (by rw [l, CT.digitsOf_len])
  rw [v, CT.val_digitsOf, Nat.mod_eq_of_lt hlt]

/-- The signer after the nonce with the key as digits. -/
def p256TailD (dd : List UInt32) (digest : ByteArray) (kd : List UInt32) : Option (Nat × Nat) :=
  let a := Id.run (CT.p256MulD kd EC.P256.gx EC.P256.gy)
  if a.1 = 0 then
    let e := bits2int EC.P256 digest
    let rs := Id.run (sigMD kd a.2.1 (e % EC.P256.n) dd)
    let r := CT.val rs.1
    let s := CT.val rs.2
    if r == 0 || s == 0 then none else some (r, s)
  else none

/-- **ECDSA P-256 with the key as octets** (`PrivKey.ec`): what `certVerify` runs. -/
def ecdsaSignKey (sk : ByteArray) (digest : ByteArray) : Option (Nat × Nat) :=
  (rfc6979CTo sk digest).bind (p256TailD (keyDigits sk) digest)

theorem sigMD_eq_sigM {m : Type → Type} [Monad m] [CT.Machine m UInt32] (kd xd : List UInt32)
    (e d : Nat) : (sigMD kd xd e (CT.digitsOf 8 d) : m _) = sigM kd xd e d := by
  rw [← sigMD_digitsOf, CT.litRow_u32]

theorem p256TailD_eq (sk : ByteArray) (h : sk.size = 32) (hd : decodeBE sk < EC.P256.n)
    (digest : ByteArray) (kd : List UInt32) :
    p256TailD (keyDigits sk) digest kd = p256Tail (decodeBE sk) digest kd := by
  unfold p256TailD p256Tail
  rw [keyDigits_eq sk h, Nat.mod_eq_of_lt hd]
  simp only [sigMD_eq_sigM]

set_option maxRecDepth 100000 in
/-- **The key-octet signer is the P-256 digit signer** for every 32-octet key below `n`, hence
`ecdsaSignRef`'s (`ecdsaSignP256_eq`). -/
theorem ecdsaSignKey_eq (sk : ByteArray) (h : sk.size = 32) (hd : decodeBE sk < EC.P256.n)
    (digest : ByteArray) : ecdsaSignKey sk digest = ecdsaSignP256 (decodeBE sk) digest := by
  have hb : beN EC.P256.len (decodeBE sk) = sk := by
    rw [show EC.P256.len = sk.size by rw [h]; rfl]; exact Der.beN_decodeBE sk
  have e1 : ecdsaSignKey sk digest = (rfc6979CTo sk digest).bind (p256TailD (keyDigits sk) digest) :=
    rfl
  have e2 : ecdsaSignP256 (decodeBE sk) digest =
      (rfc6979CT (decodeBE sk) digest).bind (p256Tail (decodeBE sk) digest) := rfl
  rw [e1, e2, ← rfc6979CTo_beN, hb]
  cases rfc6979CTo sk digest with
  | none => rw [obind_none, obind_none]
  | some kd => rw [obind_some, obind_some]; exact p256TailD_eq sk h hd digest kd

/-- The events of `sigMD` are `sigM`'s, the same for every nonce, `x`, key and digest. -/
theorem sigMD_evs (kd xd dd : List UInt32) (e : Nat) (hk : kd.length = 8) (hx : xd.length = 8)
    (hd : dd.length = 8) : (sigMD kd xd e dd : Leak.Rec _).evs = sigEvs := by
  have hlt := CT.val_lt dd
  rw [hd] at hlt
  have : dd = CT.digitsOf 8 (CT.val dd) :=
    CT.val_inj _ _ (by rw [hd, CT.digitsOf_len]) (by rw [CT.val_digitsOf, Nat.mod_eq_of_lt hlt])
  rw [this, ← CT.litRow_u32 (CT.digitsOf 8 (CT.val dd)), sigMD_digitsOf]
  exact sigM_evs kd xd e _ hk hx

/-- The public point `d·G` of a key held as octets, on digits (`ecPubKey_eq`). -/
def ecPubKey (sk : ByteArray) : Option ByteArray :=
  let r := Id.run (CT.p256PubOfDigits (keyDigits sk))
  if r.1 = 0 then some (u8 4 ++ CT.wordsBytes r.2.1 ++ CT.wordsBytes r.2.2) else none

/-- The range check `1 ≤ d < n` on the key's digits, as a mask. -/
def keyInRange (sk : ByteArray) : Bool := Id.run (candOk (keyDigits sk)) != 0

theorem keyInRange_iff (sk : ByteArray) (h : sk.size = 32) :
    keyInRange sk = true ↔ 1 ≤ decodeBE sk ∧ decodeBE sk < EC.P256.n := by
  obtain ⟨l, v⟩ := keyDigits_spec sk h
  have hc := candOk_spec (m := Id) (keyDigits sk) l
  rw [CT.run_id] at hc
  unfold keyInRange
  rw [hc, v]
  simp only [bne_iff_ne, ne_eq, maskOf_ne_zero, decide_eq_true_eq]

/-- Minimal big-endian bytes of `x` (at least one byte). -/
def minBE (x : Nat) : ByteArray := beN ((Nat.log2 x + 8) / 8) x

def derLen (n : Nat) : ByteArray :=
  if n < 128 then u8 n else if n < 256 then u8 0x81 ++ u8 n else u8 0x82 ++ be16 n

/-- DER INTEGER for a non-negative integer (a leading zero byte if the top bit is set). -/
def derInt (x : Nat) : ByteArray :=
  let b := minBE x
  let b := if byteAt b 0 ≥ 0x80 then u8 0 ++ b else b
  u8 2 ++ derLen b.size ++ b

/-- DER `ECDSA-Sig-Value ::= SEQUENCE { r INTEGER, s INTEGER }`. -/
def derSig (r s : Nat) : ByteArray :=
  let body := derInt r ++ derInt s
  u8 0x30 ++ derLen body.size ++ body

/-! ## RSA-PSS (RFC 8017 §8.1.1, §9.1.1) -/

/-- EMSA-PSS-ENCODE (RFC 8017 §9.1.1) with the given salt: the encoded message `EM`. -/
def pssEncode (n : Nat) (h : RSA.Hash) (msg salt : ByteArray) : Option ByteArray :=
  let modBits := Nat.log2 n + 1
  let emBits := modBits - 1
  let emLen := (emBits + 7) / 8
  let hLen := h.len
  let sLen := salt.size
  if emLen < hLen + sLen + 2 then none else
  let hh := h.digest (zeros 8 ++ h.digest msg ++ salt)
  let db := zeros (emLen - sLen - hLen - 2) ++ u8 1 ++ salt
  let masked := xorWith db (RSA.mgf1 h hh (emLen - hLen - 1))
  let topBits := 8 * emLen - emBits
  let topMask : UInt8 := (0xff : UInt8) >>> topBits.toUInt8
  let masked := masked.set! 0 (byteAt masked 0 &&& topMask)
  some (masked ++ hh ++ u8 0xbc)

/-- The unblinded signer LeanTLS used before: EMSA-PSS-ENCODE, then RSASP1 `m ^ d mod n`
(reference for `pssSign_eq_ref`; not used at runtime). -/
def pssSignRef (n d : Nat) (h : RSA.Hash) (msg salt : ByteArray) : Option ByteArray :=
  (pssEncode n h msg salt).map fun em => beN ((Nat.log2 n + 8) / 8) (RSA.powMod (decodeBE em) d n)

/-- Modular inverse by the extended Euclidean algorithm (`none` if `gcd(a, n) ≠ 1`). Callers
check the result, so this needs no proof. -/
def modInv (a n : Nat) : Option Nat :=
  go (2 * Nat.log2 n + 8) (a % n : Nat) n 1 0
where
  go : Nat → Int → Int → Int → Int → Option Nat
    | 0, _, _, _, _ => none
    | fuel + 1, r0, r1, s0, s1 =>
      if r1 == 0 then (if r0 == 1 then some (s0 % (n : Int)).toNat else none)
      else go fuel r1 (r0 - r0 / r1 * r1) s1 (s0 - r0 / r1 * s1)

/-- RSA blinding factor: HKDF keyed with the private exponent over the per-signature salt and
message, so it is fresh per signature and unknown to the attacker (the salt alone is public: it
can be recovered from the signature). -/
def rsaBlind (n d : Nat) (seed : ByteArray) : Nat :=
  let k := (Nat.log2 n + 8) / 8
  decodeBE (HKDF.expand (hmac (beN k d) seed) (ofString "LeanTLS RSA blinding") (k + 16)) % n

/-- `m ^ d mod n` computed on the blinded base `u·m`: `(u·m)^d · t⁻¹` with `t = u^d mod n`.
Both exponentiations run on values the attacker does not know. Unlike the textbook `r^e`
blinding, the unblinding factor is computed, not derived from `e·d ≡ 1`, so equality with the
unblinded result (`blindedPow_eq`) needs no number theory. Costs a second private
exponentiation. If `t` has no inverse (`gcd(u, n) ≠ 1`, negligible) the unblinded value is used. -/
def blindedPow (n d m u : Nat) : Nat :=
  let t := RSA.powModCT u d n
  match modInv t n with
  | some ti => if t * ti % n == 1 then RSA.powModCT (u * m % n) d n * ti % n else RSA.powModCT m d n
  | none => RSA.powModCT m d n

theorem blindedPow_eq (n d m u : Nat) : blindedPow n d m u = RSA.powMod m d n := by
  unfold blindedPow
  simp only [RSA.powModCT_eq_pow, RSA.powMod_eq]
  split
  · split
    · rename_i h
      simp only [beq_iff_eq] at h
      rw [← Nat.pow_mod, Nat.mul_pow]
      exact unblind n _ _ _ h
    · rfl
  · rfl

/-- EMSA-PSS-ENCODE with the given salt, then RSASP1 with private exponent `d` on a blinded
base. `pssSign_eq_ref` proves the signature equals the unblinded `pssSignRef`. -/
def pssSign (n d : Nat) (h : RSA.Hash) (msg salt : ByteArray) : Option ByteArray :=
  (pssEncode n h msg salt).map fun em =>
    beN ((Nat.log2 n + 8) / 8) (blindedPow n d (decodeBE em) (rsaBlind n d (salt ++ em)))

/-- **Blinded RSA signing returns the same signature** as unblinded signing, for all inputs. -/
theorem pssSign_eq_ref (n d : Nat) (h : RSA.Hash) (msg salt : ByteArray) :
    pssSign n d h msg salt = pssSignRef n d h msg salt := by
  simp only [pssSign, pssSignRef, blindedPow_eq]

/-! ## Private keys -/

inductive PrivKey where
  /-- P-256 private key: the 32 big-endian octets `sk` of the scalar `d = decodeBE sk` (as the
  key file holds them; the key is never converted to a `Nat` at run time) and the SEC1 encoding
  `04 ‖ X ‖ Y` of its public point. -/
  | ec (sk : ByteArray) (pub : ByteArray)
  /-- RSA key: modulus `n`, exponents `e`, `d`, and the primes `p`, `q` (PKCS#1 `prime1/2`). -/
  | rsa (n e d p q : Nat)
  deriving Inhabited

/-- The TLS 1.3 signature scheme a key signs with: `ecdsa_secp256r1_sha256` or
`rsa_pss_rsae_sha256`. -/
def PrivKey.scheme : PrivKey → Nat
  | .ec .. => 0x0403
  | .rsa .. => 0x0804

/-- The public key the private key claims to belong to. -/
def PrivKey.pubKey : PrivKey → X509.PubKey
  | .ec _ q => .ec X509.OID_P256 q
  | .rsa n e .. => .rsa ⟨n, e⟩

/-- The public key that belongs to a private key (kept for callers of the old API). -/
def PrivKey.pub (k : PrivKey) : Option X509.PubKey := some k.pubKey

/-- SEC1 encoding of `d · G` on P-256: `d` is secret, so this runs on fixed-width digits
(`EC.p256PubOfScalar`); `ecPub_eq` gives its value. -/
def ecPub (d : Nat) : Option ByteArray := EC.p256PubOfScalar d

theorem ecPub_eq (d : Nat) : ecPub d =
    (EC.P256.toAffine (EC.P256.smulFixed d EC.P256.G)).map fun (x, y) => EC.P256.encodePoint x y :=
  EC.p256PubOfScalar_eq d

theorem decodeBE_lt32 (sk : ByteArray) (h : sk.size = 32) : decodeBE sk < 2 ^ 256 := by
  obtain ⟨l, v⟩ := keyDigits_spec sk h
  have hlt := CT.val_lt (keyDigits sk)
  rw [l, v] at hlt
  exact hlt

/-- **The public point of a key held as octets is `ecPub` of its scalar** (`d·G`). -/
theorem ecPubKey_eq (sk : ByteArray) (h : sk.size = 32) : ecPubKey sk = ecPub (decodeBE sk) := by
  unfold ecPubKey ecPub EC.p256PubOfScalar
  rw [if_pos (decodeBE_lt32 sk h), keyDigits_eq sk h]

/-- A P-256 key from its scalar alone (32 octets). -/
def PrivKey.ofScalar (d : Nat) : PrivKey := .ec (beN 32 d) ((ecPub d).getD ByteArray.empty)

/-- What a consistent key pair is, as a proposition (checked by `PrivKey.consistent`).
* EC: the key is 32 octets, `d = decodeBE sk` has `1 ≤ d < n`, the stored point decodes and lies
  on the curve, and it is `d · G`.
* RSA: `n = p · q` with `2 ≤ p`, `2 ≤ q`, `p ≠ q`, `3 ≤ e < n`, `1 ≤ d < n` and
  `e · d ≡ 1 (mod λ)` where `λ = lcm(p-1, q-1)` (this also covers keys made with `φ(n)`, since
  `λ ∣ φ(n)`). The CRT values of the key file are checked by the loader (`crtOk`). Primality of
  `p` and `q` is **not** checked (see `rsaKeyOfDer`): no proof of primality can be computed at
  load time from a PKCS#1 file. -/
def PrivKey.KeyOk : PrivKey → Prop
  | .ec sk q =>
    sk.size = 32 ∧ 1 ≤ decodeBE sk ∧ decodeBE sk < EC.P256.n ∧
    (∃ x y, EC.P256.decodePoint q = some (x, y, 1) ∧ EC.P256.onCurve x y = true) ∧
    (∃ x y, EC.P256.toAffine (EC.P256.smul (decodeBE sk) EC.P256.G) = some (x, y) ∧
      q = EC.P256.encodePoint x y)
  | .rsa n e d p q =>
    2 ≤ p ∧ 2 ≤ q ∧ p ≠ q ∧ n = p * q ∧ 3 ≤ e ∧ e < n ∧ 1 ≤ d ∧ d < n ∧
    e * d % Nat.lcm (p - 1) (q - 1) = 1

def rsaKeyOk (n e d p q : Nat) : Bool :=
  2 ≤ p && 2 ≤ q && p != q && n == p * q && 3 ≤ e && e < n && 1 ≤ d && d < n &&
    e * d % Nat.lcm (p - 1) (q - 1) == 1

/-- The EC key check, on the key's octets and digits only (`ecKeyOk_eq` gives its meaning). -/
def ecKeyOk (sk : ByteArray) (q : ByteArray) : Bool :=
  sk.size == 32 && keyInRange sk && (EC.P256.decodePoint q).isSome && ecPubKey sk == some q

theorem ecKeyOk_eq (sk q : ByteArray) : ecKeyOk sk q =
    (sk.size == 32 && (1 ≤ decodeBE sk && decodeBE sk < EC.P256.n) &&
      (EC.P256.decodePoint q).isSome && ecPub (decodeBE sk) == some q) := by
  unfold ecKeyOk
  by_cases h : sk.size = 32
  · rw [ecPubKey_eq sk h]
    have hr := keyInRange_iff sk h
    have : keyInRange sk = (decide (1 ≤ decodeBE sk) && decide (decodeBE sk < EC.P256.n)) := by
      rw [Bool.eq_iff_iff, hr]; simp
    rw [this]
  · have h' : (sk.size == 32) = false := by simpa using h
    simp only [h', Bool.false_and]

/-- Key-pair consistency check (cheap arithmetic, no signing). -/
def PrivKey.consistent : PrivKey → Bool
  | .ec sk q => ecKeyOk sk q
  | .rsa n e d p q => rsaKeyOk n e d p q

theorem consistent_keyOk (k : PrivKey) (h : k.consistent = true) : k.KeyOk := by
  cases k with
  | rsa n e d p q =>
    simp only [PrivKey.consistent, rsaKeyOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      bne_iff_ne, ne_eq] at h
    simp only [PrivKey.KeyOk]
    omega
  | ec sk q =>
    simp only [PrivKey.consistent, ecKeyOk_eq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨h0, h1, h2⟩, ⟨j, hj⟩⟩, h4⟩ := h
    obtain ⟨x, y, rfl, hon, -, -⟩ := EC.P256.decodePoint_sound q j hj
    refine ⟨h0, h1, h2, ⟨x, y, hj, hon⟩, ?_⟩
    have hlt : decodeBE sk < 2 ^ EC.P256.bits := Nat.lt_trans h2 Nat.lt_log2_self
    rw [ecPub_eq] at h4
    rw [EC.P256.smulFixed_eq_smul _ _ hlt] at h4
    cases ha : EC.P256.toAffine (EC.P256.smul (decodeBE sk) EC.P256.G) with
    | none => rw [ha] at h4; cases h4
    | some xy =>
      rw [ha] at h4
      simp only [Option.map_some, Option.some.injEq] at h4
      exact ⟨xy.1, xy.2, rfl, h4.symm⟩

/-- Equality of public keys as a `Bool`. -/
def pubKeyEq : X509.PubKey → X509.PubKey → Bool
  | .ec c1 p1, .ec c2 p2 => c1 == c2 && p1 == p2
  | .rsa a, .rsa b => a == b
  | _, _ => false

theorem pubKeyEq_eq (a b : X509.PubKey) (h : pubKeyEq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [pubKeyEq]

/-- CertificateVerify signature over `transcriptHash` (RFC 8446 §4.4.3): `(scheme, signature)`.
`salt` is used by RSA-PSS only (32 random bytes). Every signature is checked with the client's
own verifier against `k.pubKey` before it is returned (`certVerify_verifies`); on failure the
result is `none` and the handshake is aborted. -/
def certVerify (k : PrivKey) (transcriptHash salt : ByteArray) : Option (Nat × ByteArray) :=
  let msg := X509.certVerifyContent transcriptHash
  let out := match k with
    | .ec sk _ => (ecdsaSignKey sk (SHA256.hash msg)).map fun (r, s) => (0x0403, derSig r s)
    | .rsa n _ d _ _ => (pssSign n d .sha256 msg salt).map fun sig => (0x0804, sig)
  match out with
  | some (sc, sig) =>
    if X509.verifyCertificateVerify k.pubKey sc sig transcriptHash then some (sc, sig) else none
  | none => none

/-- **Every CertificateVerify the server produces passes the LeanTLS's own verifier** under the
key's public half, for every transcript hash and salt. -/
theorem certVerify_verifies (k : PrivKey) (th salt : ByteArray) (sc : Nat) (sig : ByteArray)
    (h : certVerify k th salt = some (sc, sig)) :
    X509.verifyCertificateVerify k.pubKey sc sig th = true := by
  unfold certVerify at h
  simp only at h
  split at h
  · split at h
    · rename_i sc' sig' _ hv
      cases h
      exact hv
    · cases h
  · cases h

/-- Fixed input of the load-time self-test signature. -/
def selfTestHash : ByteArray := SHA256.hash (ofString "LeanTLS private key self-test")
def selfTestSalt : ByteArray := zeros 32

/-- Does the private key belong to this certificate key? The key pair is consistent
(`PrivKey.KeyOk`), its public half equals the certificate's key, and a test CertificateVerify
signature is produced and passes the LeanTLS's own verifier (`matches_sound`). -/
def PrivKey.matches (k : PrivKey) (pub : X509.PubKey) : Bool :=
  k.consistent && pubKeyEq k.pubKey pub && (certVerify k selfTestHash selfTestSalt).isSome

theorem matches_sound (k : PrivKey) (pub : X509.PubKey) (h : k.matches pub = true) :
    k.KeyOk ∧ k.pubKey = pub ∧
      ∃ sc sig, certVerify k selfTestHash selfTestSalt = some (sc, sig) ∧
        X509.verifyCertificateVerify pub sc sig selfTestHash = true := by
  simp only [PrivKey.matches, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨hc, hp⟩, ⟨⟨sc, sig⟩, hs⟩⟩ := h
  have hp := pubKeyEq_eq _ _ hp
  refine ⟨consistent_keyOk k hc, hp, sc, sig, hs, ?_⟩
  rw [← hp]
  exact certVerify_verifies k _ _ sc sig hs

/-- All `-----BEGIN <label>-----` blocks of a PEM file, base64-decoded, in file order; `[]` if
the file is not valid strict PEM (`Pem.parse`, RFC 7468). -/
def pemBlocks (label pem : String) : List ByteArray :=
  (Pem.blocksWith label pem).getD []

/-- The CRT values of a PKCS#1 key agree with `d`, `p`, `q` (RFC 8017 §3.2: "dP is p's CRT
exponent, a positive integer such that e · dP ≡ 1 (mod (p − 1))", likewise dQ; "qInv is the CRT
coefficient, a positive integer less than p such that q · qInv ≡ 1 (mod p)"). Since
`e·d ≡ 1 (mod λ)` and `p − 1 ∣ λ`, `d mod (p − 1)` is the inverse of `e` mod `p − 1`, so
`dP = d mod (p − 1)`. The signer does not use them; a file whose CRT values disagree is corrupt
and refused. -/
def crtOk (v : Der.RsaPriv) : Bool :=
  v.dP == v.d % (v.p - 1) && v.dQ == v.d % (v.q - 1) && 0 < v.qInv && v.qInv < v.p &&
    v.q * v.qInv % v.p == 1

/-- A key from the octets of a PKCS#1 `RSAPrivateKey` (RFC 8017 A.1.2), read with the proved DER
decoder (`Der.decRsaPriv`, exactly one DER value). The CRT values must agree with `d`, `p`, `q`
(`crtOk`) and `(n, e, d, p, q)` must pass `PrivKey.consistent`; the CRT values are not used for
signing. Primality of `p` and `q` is not checked: the file carries no certificate of primality,
and producing one (a Pratt certificate needs the factorisation of `p − 1`, an ECPP certificate a
search of minutes to hours for 1024-bit primes) is not feasible at load time. What signing
correctness needs it for is stated in T83; every signature the server sends is checked by the
verifier first (`certVerify_verifies`), so a key with composite `p` or `q` can make a handshake
fail but cannot make the server send a signature that does not verify. -/
def rsaKeyOfDer (s : List Nat) : Except String PrivKey :=
  match Der.parseWith Der.decRsaPriv s with
  | none => .error "malformed RSA private key (PKCS#1 RSAPrivateKey, RFC 8017 A.1.2, two-prime)"
  | some v =>
    let k : PrivKey := .rsa v.n v.e v.d v.p v.q
    if crtOk v && k.consistent then .ok k
    else .error "inconsistent RSA private key (n ≠ p·q, p = q, e·d ≢ 1 mod λ(n) or CRT values)"

/-- A key from the octets of a SEC 1 `ECPrivateKey` (RFC 5915 §3), read with the proved DER
decoder (`Der.decEcPriv`). The private key is the 32-octet big-endian scalar `d` (P-256); the
curve, if given, must be P-256; the public point is computed as `d · G` and, if the key embeds
one, it must be the same (`04 ‖ X ‖ Y`, no unused bits). -/
def ecKeyOfDer (s : List Nat) : Except String PrivKey :=
  match Der.parseWith Der.decEcPriv s with
  | none => .error "malformed EC private key (SEC 1 ECPrivateKey, RFC 5915 §3)"
  | some v =>
    if v.curve ≠ none ∧ v.curve ≠ some Der.oidP256 then
      .error "only P-256 (prime256v1) EC keys are supported"
    else if v.key.length ≠ 32 then .error "EC private key: privateKey must be 32 octets (P-256)"
    else
      let sk := Der.toBytes v.key
      match ecPubKey sk with
      | none => .error "EC private key out of range"
      | some q =>
        if (PrivKey.ec sk q).consistent = false then .error "EC private key out of range"
        else if v.pub ≠ none ∧ v.pub ≠ some ⟨0, Der.octets q⟩ then
          .error "EC private key: embedded public key does not match the private scalar"
        else .ok (.ec sk q)

/-- PKCS#1 `RSAPrivateKey` (`RSA PRIVATE KEY`). -/
def parseRsa (b : ByteArray) : Except String PrivKey := rsaKeyOfDer (Der.octets b)

/-- SEC 1 `ECPrivateKey` (`EC PRIVATE KEY`). -/
def parseSec1 (b : ByteArray) : Except String PrivKey := ecKeyOfDer (Der.octets b)

/-- PKCS#8 `PrivateKeyInfo` (RFC 5208 / RFC 5958, `PRIVATE KEY`) wrapping an RSA key
(`rsaEncryption`, NULL parameters) or a P-256 key (`id-ecPublicKey`, `secp256r1`). -/
def parsePkcs8 (b : ByteArray) : Except String PrivKey :=
  match Der.parseWith Der.decPkcs8 (Der.octets b) with
  | none => .error "malformed PKCS#8 private key (RFC 5208 / RFC 5958; attributes and publicKey are not supported)"
  | some v =>
    if Der.isRsaAlg v.alg then rsaKeyOfDer v.key
    else if Der.isEcP256Alg v.alg then ecKeyOfDer v.key
    else if v.alg.oid = Der.oidEcPublicKey then .error "only P-256 (prime256v1) EC keys are supported"
    else .error "unsupported private key algorithm"

/-- The key in a PEM block, by label; `none` for a block that is not a private key. -/
def keyOfBlock (lab : List UInt8) (der : ByteArray) : Option (Except String PrivKey) :=
  if lab = "PRIVATE KEY".toUTF8.toList then some (parsePkcs8 der)
  else if lab = "EC PRIVATE KEY".toUTF8.toList then some (parseSec1 der)
  else if lab = "RSA PRIVATE KEY".toUTF8.toList then some (parseRsa der)
  else none

/-- Load a private key from PEM: `PRIVATE KEY` (PKCS#8), `EC PRIVATE KEY` (SEC 1) or
`RSA PRIVATE KEY` (PKCS#1). The file must be valid strict PEM (`Pem.parse`) and hold exactly one
private-key block (other blocks, e.g. certificates, are ignored). Encrypted keys are not
supported. -/
def parsePrivateKeyPem (pem : String) : Except String PrivKey :=
  if pem.contains "ENCRYPTED" then .error "encrypted private keys are not supported"
  else match Pem.parse pem.toUTF8.toList with
    | none => .error "malformed PEM (RFC 7468)"
    | some bs =>
      match bs.filterMap (fun p => keyOfBlock p.1 ⟨p.2.toArray⟩) with
      | [r] => r
      | [] => .error "no private key found in PEM"
      | _ => .error "more than one private key in PEM"

end LeanTLS.Sign
