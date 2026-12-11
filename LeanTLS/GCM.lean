import LeanTLS.AES
/-!
# Galois/Counter Mode with AES-128 (NIST SP 800-38D)

Written from SP 800-38D with its names:
* `gfmul` — the product `X • Y` in GF(2^128), Algorithm 1 (§6.3), bit by bit;
* `ghash` — GHASH_H, Algorithm 2 (§6.4);
* `inc32`, `gctr` — the counter increment and GCTR_K, Algorithm 3 (§6.2, §6.5);
* `j0`, `tag`, `encrypt` — GCM-AE_K, Algorithm 4 (§7.1), with a 128-bit tag;
* `decrypt` — GCM-AD_K, Algorithm 5 (§7.2): the plaintext, or `none` (FAIL) when the tag differs.

A 128-bit block `X = x_0 x_1 … x_127` is the number whose most significant bit is `x_0`
(`decodeBE` of its 16 bytes): bit `x_i` is `testBit (127 - i)`, "rightshift" is division by 2 and
`LSB_1(V)` is `V mod 2`.

**Speed.** `gfmul` on `Nat` makes every step a bignum operation. `gfmulFast` runs the same
128 steps on two 64-bit words per block; `gfmulFast_eq` proves it equal to `gfmul` for all
inputs, and the `@[csimp]` lemma `gfmul_eq_gfmulFast` makes the compiler use it. Every definition
and theorem keeps talking about `gfmul`.

Not constant-time: the bit-serial multiplication branches on the bits of `H` and of the data.
SP 800-38D's length limits (plaintext ≤ 2^39 − 256 bits, AAD ≤ 2^64 − 1 bits) are far above
TLS record sizes and are not checked.
-/
namespace LeanTLS.GCM

/-! ## GF(2^128): Algorithm 1 -/

/-- `R = 11100001 ‖ 0^120`. -/
def R : Nat := 0xE1 * 2 ^ 120

/-- Step `i` of Algorithm 1 on `(Z_i, V_i)`: `Z_{i+1} = Z_i ⊕ V_i` if `x_i = 1`, else `Z_i`;
    `V_{i+1} = V_i >> 1` if `LSB_1(V_i) = 0`, else `(V_i >> 1) ⊕ R`. -/
def mulStep (x : Nat) (zv : Nat × Nat) (i : Nat) : Nat × Nat :=
  (if x.testBit (127 - i) then zv.1 ^^^ zv.2 else zv.1,
   if zv.2 % 2 = 0 then zv.2 / 2 else zv.2 / 2 ^^^ R)

/-- `X • Y` (Algorithm 1): `Z_0 = 0^128`, `V_0 = Y`, 128 steps, result `Z_128`. Blocks are
    128-bit: only the low 128 bits of `x` and `y` are used. -/
def gfmul (x y : Nat) : Nat := ((List.range 128).foldl (mulStep x) (0, y % 2 ^ 128)).1

/-! ### The same steps on two 64-bit words -/

/-- Bit `x_i` of the block `xh·2^64 + xl`, as `0` or `1`. -/
@[inline] def bitX (xh xl : UInt64) (i : Nat) : UInt64 :=
  if i < 64 then (xh >>> UInt64.ofNat (63 - i)) &&& 1 else (xl >>> UInt64.ofNat (127 - i)) &&& 1

/-- `V ↦ V >> 1`, or `(V >> 1) ⊕ R` when `LSB_1(V) = 1`, on `V = vh·2^64 + vl`. -/
@[inline] def shiftV (vh vl : UInt64) : UInt64 × UInt64 :=
  let vh1 := vh >>> 1
  let vl1 := (vl >>> 1) + (vh <<< 63)
  (if vl &&& 1 = 0 then vh1 else vh1 ^^^ 0xE100000000000000, vl1)

/-- Algorithm 1 with `Z = zh·2^64 + zl`, `V = vh·2^64 + vl`: `n` steps left, the next is `i`. -/
def mulLoop (xh xl : UInt64) : Nat → Nat → UInt64 → UInt64 → UInt64 → UInt64 → UInt64 × UInt64
  | 0, _, zh, zl, _, _ => (zh, zl)
  | n + 1, i, zh, zl, vh, vl =>
    let b := bitX xh xl i
    let v := shiftV vh vl
    mulLoop xh xl n (i + 1) (if b = 0 then zh else zh ^^^ vh) (if b = 0 then zl else zl ^^^ vl)
      v.1 v.2

/-- `gfmul` on 64-bit words. Equal to `gfmul` for all inputs (`gfmulFast_eq`). -/
def gfmulFast (x y : Nat) : Nat :=
  let r := mulLoop (UInt64.ofNat (x / 2 ^ 64)) (UInt64.ofNat x) 128 0 0 0
    (UInt64.ofNat (y / 2 ^ 64)) (UInt64.ofNat y)
  r.1.toNat * 2 ^ 64 + r.2.toNat

/-! ### Proof that `gfmulFast = gfmul` -/

/-- The block a pair of words stands for. -/
def val (h l : UInt64) : Nat := h.toNat * 2 ^ 64 + l.toNat

theorem xor_split (a b c d : Nat) (hb : b < 2 ^ 64) (hd : d < 2 ^ 64) :
    (a * 2 ^ 64 + b) ^^^ (c * 2 ^ 64 + d) = (a ^^^ c) * 2 ^ 64 + (b ^^^ d) := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.mul_comm a (2 ^ 64), Nat.mul_comm c (2 ^ 64),
    Nat.mul_comm (a ^^^ c) (2 ^ 64), Nat.testBit_two_pow_mul_add _ hb,
    Nat.testBit_two_pow_mul_add _ hd, Nat.testBit_two_pow_mul_add _ (Nat.xor_lt_two_pow hb hd)]
  by_cases hj : j < 64 <;> simp [hj, Nat.testBit_xor]

theorem bit_zero_iff (w : UInt64) (s : Nat) (hs : s < 64) :
    ((w >>> UInt64.ofNat s) &&& 1 = 0) ↔ w.toNat.testBit s = false := by
  have h64 : s % 2 ^ 64 % 64 = s := by
    rw [Nat.mod_eq_of_lt (Nat.lt_trans hs (by decide)), Nat.mod_eq_of_lt hs]
  rw [← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_shiftRight, UInt64.toNat_ofNat', h64]
  simp [Nat.testBit, Nat.and_one_is_mod, Nat.one_and_eq_mod_two]

theorem testBit_val (x : Nat) (xh xl : UInt64) (hx : x % 2 ^ 128 = val xh xl) (k : Nat)
    (hk : k < 128) :
    x.testBit k = if k < 64 then xl.toNat.testBit k else xh.toNat.testBit (k - 64) := by
  have h1 : x.testBit k = (x % 2 ^ 128).testBit k := by
    rw [Nat.testBit_mod_two_pow]; simp [hk]
  rw [h1, hx, val, Nat.mul_comm, Nat.testBit_two_pow_mul_add _ (UInt64.toNat_lt xl)]

theorem bitX_zero_iff (x : Nat) (xh xl : UInt64) (hx : x % 2 ^ 128 = val xh xl) (i : Nat)
    (hi : i < 128) : bitX xh xl i = 0 ↔ x.testBit (127 - i) = false := by
  unfold bitX
  rw [testBit_val x xh xl hx (127 - i) (by omega)]
  by_cases h64 : i < 64
  · simp only [h64, ↓reduceIte, show ¬ (127 - i < 64) by omega]
    rw [bit_zero_iff _ _ (by omega), show 127 - i - 64 = 63 - i by omega]
  · simp only [h64, ↓reduceIte, show 127 - i < 64 by omega]
    exact bit_zero_iff _ _ (by omega)

theorem shiftV_val (vh vl : UInt64) :
    val (shiftV vh vl).1 (shiftV vh vl).2 =
      if val vh vl % 2 = 0 then val vh vl / 2 else val vh vl / 2 ^^^ R := by
  have hvh := UInt64.toNat_lt vh
  have hvl := UInt64.toNat_lt vl
  have e1 : (vh >>> 1).toNat = vh.toNat / 2 := by
    simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have t1 : (1 : UInt64).toNat = 1 := rfl
  have t0 : (0 : UInt64).toNat = 0 := rfl
  have t63 : (63 : UInt64).toNat = 63 := rfl
  have e2 : ((vl >>> 1) + (vh <<< 63)).toNat = vl.toNat / 2 + vh.toNat % 2 * 2 ^ 63 := by
    rw [UInt64.toNat_add, UInt64.toNat_shiftRight, UInt64.toNat_shiftLeft, t1, t63,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
    simp only [Nat.reduceMod, Nat.reducePow] at hvh hvl ⊢
    omega
  have e3 : (vl &&& 1 = 0) ↔ val vh vl % 2 = 0 := by
    rw [← UInt64.toNat_inj, UInt64.toNat_and, t1, t0, Nat.and_one_is_mod]
    unfold val
    omega
  have hhalf : val vh vl / 2 = (vh.toNat / 2) * 2 ^ 64 + (vl.toNat / 2 + vh.toNat % 2 * 2 ^ 63) := by
    unfold val
    omega
  have hb : vl.toNat / 2 + vh.toNat % 2 * 2 ^ 63 < 2 ^ 64 := by
    omega
  unfold shiftV
  simp only []
  by_cases hc : vl &&& 1 = 0
  · rw [ite_cond_eq_true _ _ (eq_true hc), ite_cond_eq_true _ _ (eq_true (e3.mp hc)), hhalf, val, e1, e2]
  · rw [ite_cond_eq_false _ _ (eq_false hc), ite_cond_eq_false _ _ (eq_false (fun h => hc (e3.mpr h))), hhalf,
      show R = 0xE100000000000000 * 2 ^ 64 + 0 by decide, xor_split _ _ _ _ hb (by decide),
      Nat.xor_zero, val, e2, UInt64.toNat_xor, e1]
    rfl

theorem step_val (x : Nat) (xh xl : UInt64) (hx : x % 2 ^ 128 = val xh xl) (i : Nat)
    (hi : i < 128) (zh zl vh vl : UInt64) :
    mulStep x (val zh zl, val vh vl) i =
      (val (if bitX xh xl i = 0 then zh else zh ^^^ vh) (if bitX xh xl i = 0 then zl else zl ^^^ vl),
       val (shiftV vh vl).1 (shiftV vh vl).2) := by
  have hb := bitX_zero_iff x xh xl hx i hi
  unfold mulStep
  rw [shiftV_val]
  by_cases hz : bitX xh xl i = 0
  · have ht : x.testBit (127 - i) = false := hb.mp hz
    simp [hz, ht]
  · have ht : x.testBit (127 - i) = true := by
      cases h : x.testBit (127 - i)
      · exact absurd (hb.mpr h) hz
      · rfl
    simp only [hz, ht, ↓reduceIte, val]
    rw [xor_split _ _ _ _ (UInt64.toNat_lt _) (UInt64.toNat_lt _), UInt64.toNat_xor,
      UInt64.toNat_xor]

theorem mulLoop_spec (x : Nat) (xh xl : UInt64) (hx : x % 2 ^ 128 = val xh xl) :
    ∀ (n i : Nat) (zh zl vh vl : UInt64), i + n ≤ 128 →
      val (mulLoop xh xl n i zh zl vh vl).1 (mulLoop xh xl n i zh zl vh vl).2 =
        ((List.range' i n).foldl (mulStep x) (val zh zl, val vh vl)).1
  | 0, i, zh, zl, vh, vl, _ => by simp [mulLoop]
  | n + 1, i, zh, zl, vh, vl, h => by
    rw [List.range'_succ, List.foldl_cons, step_val x xh xl hx i (by omega)]
    exact mulLoop_spec x xh xl hx n (i + 1) _ _ _ _ (by omega)

/-- **The word-level multiplication computes exactly Algorithm 1**, for all inputs. -/
theorem gfmulFast_eq (x y : Nat) : gfmulFast x y = gfmul x y := by
  have hx : x % 2 ^ 128 = val (UInt64.ofNat (x / 2 ^ 64)) (UInt64.ofNat x) := by
    simp only [val, UInt64.toNat_ofNat', Nat.reducePow]
    omega
  have hy : y % 2 ^ 128 = val (UInt64.ofNat (y / 2 ^ 64)) (UInt64.ofNat y) := by
    simp only [val, UInt64.toNat_ofNat', Nat.reducePow]
    omega
  have h := mulLoop_spec x _ _ hx 128 0 0 0 (UInt64.ofNat (y / 2 ^ 64)) (UInt64.ofNat y) (by omega)
  have h0 : val 0 0 = 0 := rfl
  rw [h0, ← hy, ← List.range_eq_range'] at h
  exact h

/-- Compile `gfmul` as `gfmulFast` (justified by `gfmulFast_eq`). -/
@[csimp] theorem gfmul_eq_gfmulFast : @gfmul = @gfmulFast := by
  funext x y
  exact (gfmulFast_eq x y).symm

/-! ## GHASH (Algorithm 2) -/

/-- Block `i` (bytes `16i … 16i+15`) of `x`, as a number. -/
def block (x : ByteArray) (i : Nat) : Nat := decodeBE (x.extract (16 * i) (16 * i + 16))

/-- GHASH_H of `x = X_1 ‖ … ‖ X_m` (`x` a whole number of blocks): `Y_0 = 0`,
    `Y_i = (Y_{i-1} ⊕ X_i) • H`, result `Y_m`. -/
def ghash (h : Nat) (x : ByteArray) : Nat :=
  (List.range (x.size / 16)).foldl (fun y i => gfmul (y ^^^ block x i) h) 0

/-! ## GCTR (Algorithm 3) -/

/-- `inc32`: the last 32 bits of the block, plus one modulo 2^32 (§6.2). -/
def inc32 (cb : ByteArray) : ByteArray :=
  cb.extract 0 12 ++ beN 4 (decodeBE (cb.extract 12 16) + 1)

/-- `CIPH_K(CB_1) ‖ … ‖ CIPH_K(CB_n)` with `CB_1 = ICB`, `CB_j = inc32(CB_{j-1})`. -/
def keystream (key icb : ByteArray) (n : Nat) : ByteArray :=
  let w := AES.keyExpansion key
  ((List.range n).foldl (fun (st : ByteArray × ByteArray) _ =>
    match st with
    | (acc, cb) => (acc ++ AES.cipherW w cb, inc32 cb)) (ByteArray.empty, icb)).1

/-- GCTR_K(ICB, X): `Y_i = X_i ⊕ CIPH_K(CB_i)`, the last (partial) block XORed with the most
    significant bits of its `CIPH_K(CB_n)` — that is, `X` XORed with the keystream, which
    `xorWith` cuts to the length of `X`. -/
def gctr (key icb x : ByteArray) : ByteArray :=
  xorWith x (keystream key icb ((x.size + 15) / 16))

@[simp] theorem gctr_size (k icb x : ByteArray) : (gctr k icb x).size = x.size := xorWith_size _ _

/-- GCTR is its own inverse (same key and initial counter block). -/
theorem gctr_gctr (k icb x : ByteArray) : gctr k icb (gctr k icb x) = x := by
  unfold gctr
  rw [xorWith_size]
  exact xorWith_xorWith _ _

/-! ## GCM-AE and GCM-AD (Algorithms 4 and 5), 128-bit tags -/

/-- `H = CIPH_K(0^128)`. -/
def hashKey (key : ByteArray) : Nat := decodeBE (AES.encrypt key (zeros 16))

/-- `0^v` that pads `n` bytes to a whole number of blocks. -/
def pad (n : Nat) : ByteArray := zeros ((16 - n % 16) % 16)

/-- The pre-counter block: `IV ‖ 0^31 ‖ 1` for a 96-bit IV, otherwise
    `GHASH_H(IV ‖ 0^(s+64) ‖ [len(IV)]_64)`. -/
def j0 (h : Nat) (iv : ByteArray) : ByteArray :=
  if iv.size = 12 then iv ++ beN 4 1
  else beN 16 (ghash h (iv ++ pad iv.size ++ zeros 8 ++ beN 8 (8 * iv.size)))

/-- `T = GCTR_K(J0, S)` with `S = GHASH_H(A ‖ 0^v ‖ C ‖ 0^u ‖ [len(A)]_64 ‖ [len(C)]_64)`. -/
def tag (key iv aad c : ByteArray) : ByteArray :=
  let h := hashKey key
  let s := ghash h (aad ++ pad aad.size ++ c ++ pad c.size ++ beN 8 (8 * aad.size) ++
    beN 8 (8 * c.size))
  gctr key (j0 h iv) (beN 16 s)

@[simp] theorem tag_size (k iv a c : ByteArray) : (tag k iv a c).size = 16 := by
  simp [tag]

/-- GCM-AE_K(IV, P, A) = (C, T): `C = GCTR_K(inc32(J0), P)`, `T = tag`. -/
def encrypt (key iv aad p : ByteArray) : ByteArray × ByteArray :=
  let c := gctr key (inc32 (j0 (hashKey key) iv)) p
  (c, tag key iv aad c)

/-- GCM-AD_K(IV, C, A, T): `P = GCTR_K(inc32(J0), C)` if `T` equals the tag recomputed from
    `C` and `A`, otherwise FAIL (`none`). -/
def decrypt (key iv aad c t : ByteArray) : Option ByteArray :=
  if t = tag key iv aad c then some (gctr key (inc32 (j0 (hashKey key) iv)) c) else none

/-- GCM-AD inverts GCM-AE. -/
theorem decrypt_encrypt (k iv a p : ByteArray) :
    decrypt k iv a (encrypt k iv a p).1 (encrypt k iv a p).2 = some p := by
  simp [decrypt, encrypt, gctr_gctr]

/-- GCM-AD returns a plaintext only when the tag is exactly the one recomputed from the
    ciphertext and the additional data. -/
theorem decrypt_some (k iv a c t p : ByteArray) (h : decrypt k iv a c t = some p) :
    t = tag k iv a c ∧ p = gctr k (inc32 (j0 (hashKey k) iv)) c := by
  unfold decrypt at h
  split at h
  · rename_i ht
    exact ⟨ht, (Option.some.inj h).symm⟩
  · cases h

end LeanTLS.GCM
