import LeanTLS.Spec.X25519Spec
import LeanTLS.X25519
import LeanTLS.Curve.Props
import LeanTLS.Spec.ChaChaProps
import LeanTLS.CT.LadderProps
/-!
# X25519 computes RFC 7748 §5

`x25519_eq`: for every scalar and u-coordinate (any byte arrays), `LeanTLS.X25519.x25519` — the function
the key exchange calls — returns the octets of RFC 7748's `X25519(k, u)` (`Spec.X25519.x25519`):
* `decodeScalar_eq`: the code's arithmetic clamping (`2^254 + (n mod 2^254) / 8 · 8`) is
  `decodeScalar25519`'s `k[0] &= 248; k[31] &= 127; k[31] |= 64`;
* `decodeU_eq`: the code's `decodeLE(u) mod 2^255 mod p` is `decodeUCoordinate` (bit 255
  masked) reduced into `GF(p)`;
* `ladder_eq`: the code's ladder over natural numbers modulo `p` (arithmetic `cswap`, `Bool`
  swap flag, `testBit`) is the RFC's ladder over `GF(p)`, including the final `x_2 · z_2^(p-2)`.

These are stated against `LeanTLS.X25519.x25519` (the fixed-width digit ladder of `LeanTLS.CT`,
what the binaries run) and `LeanTLS.X25519.ladder`; the proof goes through `x25519_eq_nat` (the
digit ladder equals the `Nat` reference `x25519Nat`) and the `Nat`-based field operations
(`fadd`, `fsub`, `fmul`, `powMod`).
-/
namespace LeanTLS.Spec.X25519Props
open LeanTLS LeanTLS.Spec.X25519
open LeanTLS.Spec.ChaChaProps (toL decodeLE_eq toL_extract toUInt8_mod)
open LeanTLS.Curve (ofNat_add ofNat_sub ofNat_mul ofNat_pow ofNat_val)

/-! ## Decoding -/

theorem sum_range_shift (f : Nat → Nat) : ∀ n,
    ((List.range n).map fun i => f i * 2 ^ (8 * (i + 1))).sum =
      256 * ((List.range n).map fun i => f i * 2 ^ (8 * i)).sum
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.map_append, List.sum_append, List.sum_append,
      sum_range_shift f n]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
    rw [show 8 * (n + 1) = 8 + 8 * n by omega, Nat.pow_add]
    grind

theorem sum_zero (n : Nat) : ((List.range n).map fun _ => (0 : Nat)).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; rfl

/-- Little-endian value of the first `n` octets (missing octets are 0). -/
theorem leNum_take : ∀ (n : Nat) (l : List UInt8),
    ChaCha.leNum (l.take n) = ((List.range n).map fun i => (l.getD i 0).toNat * 2 ^ (8 * i)).sum
  | 0, _ => rfl
  | n + 1, [] => by
    simp only [List.take_nil, ChaCha.leNum, List.foldr_nil, List.getD_nil, UInt8.toNat_zero,
      Nat.zero_mul]
    exact (sum_zero (n + 1)).symm
  | n + 1, x :: l => by
    rw [List.take_succ_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
    simp only [ChaCha.leNum, List.foldr_cons] at *
    have := leNum_take n l
    simp only [ChaCha.leNum] at this
    rw [this]
    have e : ((List.range n).map ((fun i => ((x :: l).getD i 0).toNat * 2 ^ (8 * i)) ∘ Nat.succ)) =
        (List.range n).map fun i => (l.getD i 0).toNat * 2 ^ (8 * (i + 1)) := by
      apply List.map_congr_left; intro i _; simp
    rw [e, sum_range_shift]
    simp

theorem sum32 (f : Nat → Nat) : ((List.range 32).map f).sum =
    f 0 + (f 1 + (f 2 + (f 3 + (f 4 + (f 5 + (f 6 + (f 7 + (f 8 + (f 9 + (f 10 + (f 11 + (f 12 + (f 13 + (f 14 + (f 15 + (f 16 + (f 17 + (f 18 + (f 19 + (f 20 + (f 21 + (f 22 + (f 23 + (f 24 + (f 25 + (f 26 + (f 27 + (f 28 + (f 29 + (f 30 + (f 31 + (0)))))))))))))))))))))))))))))))) := rfl

theorem getD_octets32 (l : Octets) (i : Nat) (hi : i < 32) : (octets32 l).getD i 0 = l.getD i 0 := by
  simp [octets32, List.getD_eq_getElem?_getD, hi]

theorem getD_set2 (l : Octets) (a b : UInt8) (i : Nat) (hi : i < 32) :
    (((octets32 l).set 0 a).set 31 b).getD i 0 =
      if i = 31 then b else if i = 0 then a else l.getD i 0 := by
  rw [← getD_octets32 l i hi]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  have hl : (octets32 l).length = 32 := by simp [octets32]
  by_cases h31 : i = 31
  · subst h31; simp [hl]
  · by_cases h0 : i = 0
    · subst h0; simp [hl]
    · simp [h31, h0, Ne.symm h31, Ne.symm h0]

theorem getD_set1 (l : Octets) (b : UInt8) (i : Nat) (hi : i < 32) :
    ((octets32 l).set 31 b).getD i 0 = if i = 31 then b else l.getD i 0 := by
  rw [← getD_octets32 l i hi]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  have hl : (octets32 l).length = 32 := by simp [octets32]
  by_cases h31 : i = 31
  · subst h31; simp [hl]
  · simp [h31, Ne.symm h31]

theorem u248 : (248 : UInt8).toNat = 248 := rfl
theorem u127 : (127 : UInt8).toNat = 127 := rfl
theorem u64 : (64 : UInt8).toNat = 64 := rfl

theorem decodeLE_32 (k : ByteArray) : decodeLE (k.extract 0 32) =
    ((List.range 32).map fun i => ((toL k).getD i 0).toNat * 2 ^ (8 * i)).sum := by
  rw [decodeLE_eq, toL_extract, List.drop_zero, Nat.sub_zero, leNum_take]

theorem and248 : ∀ n, n < 256 → n &&& 248 = n - n % 8 := by decide +kernel
theorem clampTop : ∀ n, n < 256 → (n &&& 127) ||| 64 = n % 64 + 64 := by decide +kernel
theorem and127 : ∀ n, n < 256 → n &&& 127 = n % 128 := by decide +kernel

section Dec

/-- **`decodeScalar25519`**: the code's clamping is the RFC's. -/
theorem decodeScalar_eq (k : ByteArray) : LeanTLS.X25519.decodeScalar k = decodeScalar25519 (toL k) := by
  unfold LeanTLS.X25519.decodeScalar decodeScalar25519 decodeLittleEndian LeanTLS.X25519.clamp bits
  rw [decodeLE_32]
  generalize toL k = l
  dsimp only
  have g0 : ((octets32 l).getD 0 0) = l.getD 0 0 := getD_octets32 l 0 (by decide)
  have g31 : (((octets32 l).set 0 (l.getD 0 0 &&& 248)).getD 31 0) = l.getD 31 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (by decide), ← List.getD_eq_getElem?_getD,
      getD_octets32 l 31 (by decide)]
  rw [g0, g31, show (255 + 7) / 8 = 32 from rfl, sum32, sum32]
  simp (disch := decide) only [getD_set2, ↓reduceIte, UInt8.toNat_or, UInt8.toNat_and, u248, u127, u64,
    Nat.reduceMul, Nat.reducePow, Nat.reduceEqDiff]
  rw [and248 _ (l.getD 0 0).toNat_lt, clampTop _ (l.getD 31 0).toNat_lt]
  have := (l.getD 0 0).toNat_lt
  have := (l.getD 1 0).toNat_lt
  have := (l.getD 2 0).toNat_lt
  have := (l.getD 3 0).toNat_lt
  have := (l.getD 4 0).toNat_lt
  have := (l.getD 5 0).toNat_lt
  have := (l.getD 6 0).toNat_lt
  have := (l.getD 7 0).toNat_lt
  have := (l.getD 8 0).toNat_lt
  have := (l.getD 9 0).toNat_lt
  have := (l.getD 10 0).toNat_lt
  have := (l.getD 11 0).toNat_lt
  have := (l.getD 12 0).toNat_lt
  have := (l.getD 13 0).toNat_lt
  have := (l.getD 14 0).toNat_lt
  have := (l.getD 15 0).toNat_lt
  have := (l.getD 16 0).toNat_lt
  have := (l.getD 17 0).toNat_lt
  have := (l.getD 18 0).toNat_lt
  have := (l.getD 19 0).toNat_lt
  have := (l.getD 20 0).toNat_lt
  have := (l.getD 21 0).toNat_lt
  have := (l.getD 22 0).toNat_lt
  have := (l.getD 23 0).toNat_lt
  have := (l.getD 24 0).toNat_lt
  have := (l.getD 25 0).toNat_lt
  have := (l.getD 26 0).toNat_lt
  have := (l.getD 27 0).toNat_lt
  have := (l.getD 28 0).toNat_lt
  have := (l.getD 29 0).toNat_lt
  have := (l.getD 30 0).toNat_lt
  have := (l.getD 31 0).toNat_lt
  omega

theorem decodeU_core (l : Octets) :
    ((List.range 32).map fun i => (l.getD i 0).toNat * 2 ^ (8 * i)).sum % 2 ^ 255 =
      decodeUCoordinate l := by
  unfold decodeUCoordinate decodeLittleEndian bits
  dsimp only
  have g31 : (octets32 l).getD 31 0 = l.getD 31 0 := getD_octets32 l 31 (by decide)
  rw [g31, show (255 + 7) / 8 = 32 from rfl, sum32, sum32]
  simp (disch := decide) only [getD_set1, ↓reduceIte, UInt8.toNat_and, u127,
    Nat.reduceMul, Nat.reducePow, Nat.reduceEqDiff]
  rw [and127 _ (l.getD 31 0).toNat_lt]
  have := (l.getD 0 0).toNat_lt
  have := (l.getD 1 0).toNat_lt
  have := (l.getD 2 0).toNat_lt
  have := (l.getD 3 0).toNat_lt
  have := (l.getD 4 0).toNat_lt
  have := (l.getD 5 0).toNat_lt
  have := (l.getD 6 0).toNat_lt
  have := (l.getD 7 0).toNat_lt
  have := (l.getD 8 0).toNat_lt
  have := (l.getD 9 0).toNat_lt
  have := (l.getD 10 0).toNat_lt
  have := (l.getD 11 0).toNat_lt
  have := (l.getD 12 0).toNat_lt
  have := (l.getD 13 0).toNat_lt
  have := (l.getD 14 0).toNat_lt
  have := (l.getD 15 0).toNat_lt
  have := (l.getD 16 0).toNat_lt
  have := (l.getD 17 0).toNat_lt
  have := (l.getD 18 0).toNat_lt
  have := (l.getD 19 0).toNat_lt
  have := (l.getD 20 0).toNat_lt
  have := (l.getD 21 0).toNat_lt
  have := (l.getD 22 0).toNat_lt
  have := (l.getD 23 0).toNat_lt
  have := (l.getD 24 0).toNat_lt
  have := (l.getD 25 0).toNat_lt
  have := (l.getD 26 0).toNat_lt
  have := (l.getD 27 0).toNat_lt
  have := (l.getD 28 0).toNat_lt
  have := (l.getD 29 0).toNat_lt
  have := (l.getD 30 0).toNat_lt
  have := (l.getD 31 0).toNat_lt
  omega

/-- **`decodeUCoordinate`**: the code's u-coordinate is the RFC's, reduced modulo `p`. -/
theorem decodeU_eq (u : ByteArray) : LeanTLS.X25519.decodeU u = decodeUCoordinate (toL u) % p := by
  unfold LeanTLS.X25519.decodeU
  rw [decodeLE_32, decodeU_core]
  rfl

end Dec


/-! ## The ladder -/

/-- The code's state `(x2, z2, x3, z3, swap)` represents the RFC's. -/
def Rel (st : LeanTLS.X25519.LadderState) (s : St) : Prop :=
  Fin.ofNat p st.1 = s.x2 ∧ Fin.ofNat p st.2.1 = s.z2 ∧ Fin.ofNat p st.2.2.1 = s.x3 ∧
    Fin.ofNat p st.2.2.2.1 = s.z3 ∧ st.2.2.2.2.toNat = s.swap

theorem pP : LeanTLS.X25519.p = p := rfl

theorem fadd_eq (a b : Nat) : Fin.ofNat p (LeanTLS.X25519.fadd a b) = Fin.ofNat p a + Fin.ofNat p b :=
  ofNat_add a b
theorem fsub_eq (a b : Nat) : Fin.ofNat p (LeanTLS.X25519.fsub a b) = Fin.ofNat p a - Fin.ofNat p b :=
  ofNat_sub a b
theorem fmul_eq (a b : Nat) : Fin.ofNat p (LeanTLS.X25519.fmul a b) = Fin.ofNat p a * Fin.ofNat p b :=
  ofNat_mul a b

theorem sq (x : F) : x ^ 2 = x * x := by
  apply Fin.ext; simp [Fin.val_pow, Fin.val_mul, Nat.pow_two]

theorem testBit_kt (k t : Nat) : (k.testBit t).toNat = (k >>> t) % 2 := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  by_cases h : k / 2 ^ t % 2 = 1 <;> simp [h] <;> omega

theorem bxor_toNat (a b : Bool) : (a ^^ b).toNat = a.toNat ^^^ b.toNat := by
  cases a <;> cases b <;> rfl

theorem rel_step (k : Nat) (u : Nat) (st : LeanTLS.X25519.LadderState) (s : St) (h : Rel st s) (t : Nat) :
    Rel (LeanTLS.X25519.ladderStep u st (k.testBit t)) (step k (Fin.ofNat p u) s t) := by
  obtain ⟨x2, z2, x3, z3, sw⟩ := st
  obtain ⟨hx2, hz2, hx3, hz3, hsw⟩ := h
  have hb : (sw ^^ k.testBit t).toNat = s.swap ^^^ (k >>> t) % 2 := by
    rw [bxor_toNat, hsw, testBit_kt]
  unfold LeanTLS.X25519.ladderStep step cswap
  simp only [LeanTLS.X25519.cswap_eq]
  by_cases hs : (sw ^^ k.testBit t) = true
  · have h1 : s.swap ^^^ (k >>> t) % 2 = 1 := by rw [← hb, hs]; rfl
    simp only [hs, h1, ↓reduceIte]
    refine ⟨?_, ?_, ?_, ?_, testBit_kt k t⟩ <;>
      simp only [fadd_eq, fsub_eq, fmul_eq, hx2, hz2, hx3, hz3, sq, LeanTLS.X25519.a24, a24] <;> rfl
  · have h1 : s.swap ^^^ (k >>> t) % 2 ≠ 1 := by
      rw [← hb]; simp only [Bool.not_eq_true] at hs; rw [hs]; decide
    simp only [hs, h1, ↓reduceIte, Bool.false_eq_true]
    refine ⟨?_, ?_, ?_, ?_, testBit_kt k t⟩ <;>
      simp only [fadd_eq, fsub_eq, fmul_eq, hx2, hz2, hx3, hz3, sq, LeanTLS.X25519.a24, a24] <;> rfl

theorem rel_fold (k u : Nat) : ∀ (l : List Nat) (st : LeanTLS.X25519.LadderState) (s : St), Rel st s →
    Rel (l.foldl (fun st t => LeanTLS.X25519.ladderStep u st (k.testBit t)) st)
      (l.foldl (step k (Fin.ofNat p u)) s)
  | [], _, _, h => h
  | t :: l, st, s, h => rel_fold k u l _ _ (rel_step k u st s h t)

private theorem powMod_fold (b e m : Nat) : ∀ j : Nat,
    (List.range j).reverse.foldl (fun r t =>
      let r := r * r % m
      if e.testBit t then r * b % m else r) (b ^ (e / 2 ^ j) % m) = b ^ e % m
  | 0 => by simp
  | j + 1 => by
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.foldl_cons]
    rw [RSA.powMod_step]
    exact powMod_fold b e m j

theorem powMod_eq (b e m : Nat) (he : e < 2 ^ 256) : LeanTLS.X25519.powMod b e m = b ^ e % m := by
  unfold LeanTLS.X25519.powMod
  have := powMod_fold b e m 256
  rw [Nat.div_eq_of_lt he, Nat.pow_zero] at this
  exact this

theorem finish_eq (st : LeanTLS.X25519.LadderState) (s : St) (h : Rel st s) :
    Fin.ofNat p (LeanTLS.X25519.fmul (LeanTLS.X25519.ladderFinish st).1
      (LeanTLS.X25519.finv (LeanTLS.X25519.ladderFinish st).2)) =
      (cswap s.swap s.x2 s.x3).1 * (cswap s.swap s.z2 s.z3).1 ^ (p - 2) := by
  obtain ⟨x2, z2, x3, z3, sw⟩ := st
  obtain ⟨x2', z2', x3', z3', sw'⟩ := s
  obtain ⟨hx2, hz2, hx3, hz3, hsw⟩ := h
  dsimp only at hx2 hz2 hx3 hz3 hsw
  subst hx2 hz2 hx3 hz3 hsw
  unfold LeanTLS.X25519.ladderFinish LeanTLS.X25519.finv cswap
  simp only [LeanTLS.X25519.cswap_eq]
  rw [powMod_eq _ _ _ (by decide), fmul_eq, pP, ofNat_pow]
  cases sw
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.toNat_false, Nat.zero_ne_one]
  · simp only [↓reduceIte, Bool.toNat_true]

/-- **The ladder**: `X25519.ladder k u` (the code's ladder and `X · Z⁻¹`) is the RFC's ladder
over `GF(p)`, for every scalar and every `u`. -/
theorem ladder_eq (k u : Nat) : Fin.ofNat p (LeanTLS.X25519.ladder k u) = ladder k u := by
  unfold LeanTLS.X25519.ladder ladder bits
  dsimp only
  rw [LeanTLS.X25519.ladderXZ_def]
  exact finish_eq _ _ (rel_fold k u ((List.range 255).reverse) _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩)

theorem ladder_mod (k u : Nat) : ladder k (u % p) = ladder k u := by
  unfold ladder
  rw [show Fin.ofNat p (u % p) = Fin.ofNat p u from Fin.ext (by simp)]

/-- **RFC 7748 §5: `LeanTLS.X25519.x25519` is `X25519(k, u)`**, for every scalar and u-coordinate. -/
theorem x25519_eq (k u : ByteArray) : toL (LeanTLS.X25519.x25519 k u) = x25519 (toL k) (toL u) := by
  rw [LeanTLS.X25519.x25519_eq_nat]
  unfold LeanTLS.X25519.x25519Nat x25519 LeanTLS.X25519.encodeU encodeUCoordinate
  rw [ChaChaProps.leN_eq, decodeScalar_eq, decodeU_eq, ← ladder_mod, ← ladder_eq, ofNat_val, pP]
  rfl

end LeanTLS.Spec.X25519Props
