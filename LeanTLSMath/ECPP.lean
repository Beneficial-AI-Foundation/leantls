import LeanTLSMath.Bridge
import LeanTLS.Curve.Pratt
/-!
# Elliptic-curve primality certificates (Goldwasser–Kilian / Atkin–Morain), checked in Lean

A checker over `ℕ` modulo `N` (Jacobian coordinates, no inversions; every case split is guarded by
`gcd(·, N) = 1` or `≡ 0 (mod N)`), and its soundness:

* `smulJ_rep`: for every prime `ℓ ∣ N`, a successful run of `smulJ N a k P` computes, modulo `ℓ`,
  `k • P` in Mathlib's group of the curve `y² = x³ + a·x + b` over `ZMod ℓ`;
* `prime_of_stepOk` (the ECPP theorem): if `N` is odd, `gcd(4a³ + 27b², N) = 1`, `(x, y)` is on the
  curve modulo `N`, `Q = [k](x, y)` has `gcd(Z_Q, N) = 1`, `[q]Q ≡ O (mod N)`, `q` is prime and
  `(q - 1)² > 4N`, then `N` is prime. (If not, a prime `ℓ ∣ N` with `ℓ² ≤ N` would carry a point
  of order `q`, but the curve has at most `2ℓ + 1` points over `ZMod ℓ`.)

The same checker with `N = p` (prime) computes `n • G` in the group (`smulJ_rep`), which gives
`n·G = O` for the NIST base points (`LeanTLSMath.Order`).
-/
namespace LeanTLSMath.ECPP
open LeanTLS WeierstrassCurve LeanTLSMath

abbrev Jac := ℕ × ℕ × ℕ

/-- `x - y` modulo `N`. -/
def subN (N x y : ℕ) : ℕ := (x + N - y % N) % N

/-- `z` is `0` or a unit modulo `N`. -/
def okZ (N z : ℕ) : Bool := z % N == 0 || Nat.gcd z N == 1

/-- Jacobian doubling (`a` arbitrary): `M = 3X² + aZ⁴`, `S = 4XY²`, `X₃ = M² - 2S`,
`Y₃ = M(S - X₃) - 8Y⁴`, `Z₃ = 2YZ`. -/
def dblJ (N a : ℕ) (P : Jac) : Jac :=
  let X := P.1
  let Y := P.2.1
  let Z := P.2.2
  let YY := Y * Y % N
  let S := 4 * X * YY % N
  let ZZ := Z * Z % N
  let M := (3 * X * X + a * ZZ * ZZ) % N
  let X3 := subN N (M * M) (2 * S)
  (X3, subN N (M * subN N S X3) (8 * YY * YY), 2 * Y * Z % N)

/-- Jacobian addition, defined only when every case split is decided the same way modulo every
prime factor of `N`. -/
def addJ (N a : ℕ) (P Q : Jac) : Option Jac :=
  if !(okZ N P.2.2 && okZ N Q.2.2) then none
  else if P.2.2 % N == 0 then some Q
  else if Q.2.2 % N == 0 then some P
  else
    let Z1Z1 := P.2.2 * P.2.2 % N
    let Z2Z2 := Q.2.2 * Q.2.2 % N
    let U1 := P.1 * Z2Z2 % N
    let U2 := Q.1 * Z1Z1 % N
    let S1 := P.2.1 * Q.2.2 * Z2Z2 % N
    let S2 := Q.2.1 * P.2.2 * Z1Z1 % N
    let H := subN N U2 U1
    let R := subN N S2 S1
    if Nat.gcd H N == 1 then
      let HH := H * H % N
      let HHH := H * HH % N
      let V := U1 * HH % N
      let X3 := subN N (subN N (R * R) HHH) (2 * V)
      some (X3, subN N (R * subN N V X3) (S1 * HHH), P.2.2 * Q.2.2 * H % N)
    else if H % N == 0 then
      if R % N == 0 then some (dblJ N a P)
      else if Nat.gcd R N == 1 then some (0, 1, 0)
      else none
    else none

/-- Left-to-right double-and-add. -/
def smulJ (N a k : ℕ) (P : Jac) : Option Jac :=
  (List.range (Nat.log2 k + 1)).reverse.foldl (fun acc t => acc.bind fun A =>
    if k.testBit t then addJ N a (dblJ N a A) P else some (dblJ N a A)) (some (0, 1, 0))

/-! ## Reduction modulo a prime factor -/

section Sound
variable {ℓ N : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (hd : ℓ ∣ N) (hN0 : 0 < N)

include hd in
theorem castN : (N : ZMod ℓ) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd

include hd in
theorem castMod (x : ℕ) : ((x % N : ℕ) : ZMod ℓ) = x := by
  conv_rhs => rw [← Nat.mod_add_div x N]
  push_cast
  rw [castN hd]; ring

include hd hN0 in
theorem castSub (x y : ℕ) : ((subN N x y : ℕ) : ZMod ℓ) = x - y := by
  unfold subN
  have := Nat.mod_lt y hN0
  rw [castMod hd, Nat.cast_sub (by omega), Nat.cast_add, castMod hd, castN hd]
  ring

include hd in
theorem cast_eq_zero_of_mod {z : ℕ} (h : z % N = 0) : (z : ZMod ℓ) = 0 := by
  rw [← castMod hd, h, Nat.cast_zero]

include hd in
theorem cast_ne_zero_of_gcd {z : ℕ} (h : Nat.gcd z N = 1) : (z : ZMod ℓ) ≠ 0 := by
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  have := Nat.dvd_gcd h0 hd
  rw [h] at this
  exact (Fact.out : ℓ.Prime).one_lt.ne' (Nat.dvd_one.1 this)

variable (a b : ℕ)

/-- The curve over `ZMod ℓ`. -/
abbrev E := W (Fin.ofNat ℓ a) (Fin.ofNat ℓ b)

theorem E_a₄ : (E (ℓ := ℓ) a b).a₄ = (a : ZMod ℓ) := φ_ofNat a
theorem E_a₆ : (E (ℓ := ℓ) a b).a₆ = (b : ZMod ℓ) := φ_ofNat b

/-- `J = (X, Y, Z)` represents `P` modulo `ℓ`. -/
def RepJ (J : Jac) : (E (ℓ := ℓ) a b).Point → Prop
  | .zero => ((J.2.2 : ℕ) : ZMod ℓ) = 0
  | .some x y _ => ((J.2.2 : ℕ) : ZMod ℓ) ≠ 0 ∧ x * (J.2.2 : ZMod ℓ) ^ 2 = J.1 ∧
      y * (J.2.2 : ZMod ℓ) ^ 3 = J.2.1

theorem rep_zero_iff {J : Jac} {P : (E (ℓ := ℓ) a b).Point} (h : RepJ a b J P) :
    ((J.2.2 : ℕ) : ZMod ℓ) = 0 ↔ P = 0 := by
  cases P with
  | zero => exact ⟨fun _ => rfl, fun _ => h⟩
  | some x y hs => exact ⟨fun e => absurd e h.1, fun e => absurd e (Affine.Point.some_ne_zero _)⟩

theorem negY_E (x y : ZMod ℓ) : (E (ℓ := ℓ) a b).negY x y = -y := W_negY _ _ x y

variable (h2 : 2 < ℓ)
include hd hN0 h2

theorem dbl_rep (J : Jac) (P : (E (ℓ := ℓ) a b).Point) (h : RepJ a b J P) :
    RepJ a b (dblJ N a J) (P + P) := by
  obtain ⟨X, Y, Z⟩ := J
  have h2ne : (2 : ZMod ℓ) ≠ 0 := two_ne h2
  cases P with
  | zero =>
    rw [← Affine.Point.zero_def, zero_add]
    show (((2 * Y * Z % N : ℕ)) : ZMod ℓ) = 0
    rw [castMod hd]; push_cast
    rw [show ((Z : ℕ) : ZMod ℓ) = 0 from h]; ring
  | some x y hs =>
    obtain ⟨hZ, hX, hY⟩ := h
    dsimp only at hZ hX hY
    have h4ne : (4 : ZMod ℓ) ≠ 0 := by
      rw [show (4 : ZMod ℓ) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
    by_cases hy : y = (E (ℓ := ℓ) a b).negY x y
    · rw [Affine.Point.add_self_of_Y_eq hy]
      rw [negY_E] at hy
      have y0 : y = 0 := by
        have : (2 : ZMod ℓ) * y = 0 := by linear_combination hy
        exact (mul_eq_zero.1 this).resolve_left h2ne
      show (((2 * Y * Z % N : ℕ)) : ZMod ℓ) = 0
      rw [castMod hd]; push_cast
      rw [← hY, y0]; ring
    · rw [Affine.Point.add_self_of_Y_ne hy]
      have hy0 : y ≠ 0 := fun e => hy (by rw [negY_E, e, neg_zero])
      have hyy : y + y ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2ne hy0
      refine ⟨?_, ?_, ?_⟩ <;>
        simp only [dblJ, castMod hd, castSub hd hN0, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] <;>
        (try rw [← hX]) <;> (try rw [← hY])
      · exact mul_ne_zero (mul_ne_zero h2ne (mul_ne_zero hy0 (pow_ne_zero _ hZ))) hZ
      · rw [Affine.slope_of_Y_ne rfl hy, negY_E]
        simp only [Affine.addX, E_a₄]
        simp only [E, W, sub_neg_eq_add]
        field_simp
        ring_nf
        field_simp
        ring
      · rw [Affine.slope_of_Y_ne rfl hy, negY_E]
        simp only [Affine.addY, negY_E, Affine.negAddY, Affine.addX]
        simp only [E, W, sub_neg_eq_add, φ_ofNat]
        field_simp
        ring_nf
        field_simp
        ring

omit h2 in
theorem okZ_cast {z : ℕ} (hok : okZ N z = true) : (z : ZMod ℓ) = 0 ↔ z % N = 0 := by
  unfold okZ at hok
  simp only [Bool.or_eq_true, beq_iff_eq] at hok
  constructor
  · intro h0
    rcases hok with h | h
    · exact h
    · exact absurd h0 (cast_ne_zero_of_gcd hd h)
  · exact cast_eq_zero_of_mod hd

theorem add_rep (J₁ J₂ R : Jac) (P Q : (E (ℓ := ℓ) a b).Point) (h₁ : RepJ a b J₁ P)
    (h₂ : RepJ a b J₂ Q) (h : addJ N a J₁ J₂ = some R) : RepJ a b R (P + Q) := by
  obtain ⟨X₁, Y₁, Z₁⟩ := J₁
  obtain ⟨X₂, Y₂, Z₂⟩ := J₂
  have h2ne : (2 : ZMod ℓ) ≠ 0 := two_ne h2
  have hz₁ := rep_zero_iff a b h₁
  have hz₂ := rep_zero_iff a b h₂
  dsimp only at hz₁ hz₂
  unfold addJ at h
  dsimp only at h
  split at h
  · cases h
  rename_i c1
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, Bool.not_eq_false, not_or,
    Bool.not_eq_true, Bool.and_eq_true] at c1
  split at h
  · rename_i c2
    simp only [beq_iff_eq] at c2
    cases h
    rw [hz₁.1 (cast_eq_zero_of_mod hd c2), zero_add]
    exact h₂
  rename_i c2
  split at h
  · rename_i c3
    simp only [beq_iff_eq] at c3
    cases h
    rw [hz₂.1 (cast_eq_zero_of_mod hd c3), add_zero]
    exact h₁
  rename_i c3
  simp only [beq_iff_eq] at c2 c3
  have hZ₁ : (Z₁ : ZMod ℓ) ≠ 0 := fun e => c2 ((okZ_cast hd hN0 c1.1).1 e)
  have hZ₂ : (Z₂ : ZMod ℓ) ≠ 0 := fun e => c3 ((okZ_cast hd hN0 c1.2).1 e)
  cases P with
  | zero => exact absurd (hz₁.2 rfl) hZ₁
  | some x₁ y₁ hs₁ =>
  cases Q with
  | zero => exact absurd (hz₂.2 rfl) hZ₂
  | some x₂ y₂ hs₂ =>
  obtain ⟨-, hX₁, hY₁⟩ := h₁
  obtain ⟨-, hX₂, hY₂⟩ := h₂
  dsimp only at hX₁ hY₁ hX₂ hY₂
  split at h
  · rename_i c4
    simp only [beq_iff_eq] at c4
    have hH := cast_ne_zero_of_gcd hd c4
    simp only [castSub hd hN0, castMod hd, Nat.cast_mul] at hH
    rw [← hX₁, ← hX₂] at hH
    have hx : x₁ ≠ x₂ := fun e => hH (by rw [e]; ring)
    have hx' : x₁ - x₂ ≠ 0 := sub_ne_zero.2 hx
    rw [Affine.Point.add_of_X_ne hx]
    cases h
    refine ⟨?_, ?_, ?_⟩ <;>
      simp only [castMod hd, castSub hd hN0, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] <;>
      (try rw [← hX₁]) <;> (try rw [← hX₂]) <;> (try rw [← hY₁]) <;> (try rw [← hY₂])
    · refine mul_ne_zero (mul_ne_zero hZ₁ hZ₂) ?_
      intro e; apply hx'
      have : (Z₁ : ZMod ℓ) ^ 2 * (Z₂ : ZMod ℓ) ^ 2 * (x₁ - x₂) = 0 := by linear_combination -e
      exact (mul_eq_zero.1 this).resolve_left (mul_ne_zero (pow_ne_zero _ hZ₁) (pow_ne_zero _ hZ₂))
    · rw [Affine.slope_of_X_ne hx]
      simp only [Affine.addX, E, W]
      field_simp
      ring
    · rw [Affine.slope_of_X_ne hx]
      simp only [Affine.addY, negY_E, Affine.negAddY, Affine.addX]
      simp only [E, W]
      field_simp
      ring
  split at h
  swap
  · cases h
  rename_i c5
  split at h
  · rename_i c6
    simp only [beq_iff_eq] at c5 c6
    have hH := cast_eq_zero_of_mod hd c5
    have hR := cast_eq_zero_of_mod hd c6
    simp only [castSub hd hN0, castMod hd, Nat.cast_mul] at hH hR
    rw [← hX₁, ← hX₂] at hH
    rw [← hY₁, ← hY₂] at hR
    have hZZ : (Z₁ : ZMod ℓ) ^ 2 * (Z₂ : ZMod ℓ) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hZ₁) (pow_ne_zero _ hZ₂)
    have hZZZ : (Z₁ : ZMod ℓ) ^ 3 * (Z₂ : ZMod ℓ) ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hZ₁) (pow_ne_zero _ hZ₂)
    have hx : x₁ = x₂ := by
      have : (Z₁ : ZMod ℓ) ^ 2 * (Z₂ : ZMod ℓ) ^ 2 * (x₂ - x₁) = 0 := by linear_combination hH
      exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hZZ)).symm
    have hy : y₁ = y₂ := by
      have : (Z₁ : ZMod ℓ) ^ 3 * (Z₂ : ZMod ℓ) ^ 3 * (y₂ - y₁) = 0 := by linear_combination hR
      exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hZZZ)).symm
    subst hx hy
    cases h
    exact dbl_rep hd hN0 a b h2 _ _ ⟨hZ₁, hX₁, hY₁⟩
  split at h
  swap
  · cases h
  · rename_i c6 c7
    simp only [beq_iff_eq] at c5 c7
    have hH := cast_eq_zero_of_mod hd c5
    have hR := cast_ne_zero_of_gcd hd c7
    simp only [castSub hd hN0, castMod hd, Nat.cast_mul] at hH hR
    rw [← hX₁, ← hX₂] at hH
    rw [← hY₁, ← hY₂] at hR
    have hZZ : (Z₁ : ZMod ℓ) ^ 2 * (Z₂ : ZMod ℓ) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hZ₁) (pow_ne_zero _ hZ₂)
    have hx : x₁ = x₂ := by
      have : (Z₁ : ZMod ℓ) ^ 2 * (Z₂ : ZMod ℓ) ^ 2 * (x₂ - x₁) = 0 := by linear_combination hH
      exact (sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hZZ)).symm
    have hy : y₁ ≠ y₂ := fun e => hR (by rw [e]; ring)
    have hy' : y₁ = (E (ℓ := ℓ) a b).negY x₂ y₂ := by
      by_contra hne
      exact hy (Affine.Y_eq_of_Y_ne hs₁.1 hs₂.1 hx hne)
    rw [Affine.Point.add_of_Y_eq hx hy']
    cases h
    show ((0 : ℕ) : ZMod ℓ) = 0
    exact Nat.cast_zero

theorem smulJ_rep (k : ℕ) (J : Jac) (P : (E (ℓ := ℓ) a b).Point) (h : RepJ a b J P) (R : Jac)
    (hR : smulJ N a k J = some R) : RepJ a b R (k • P) := by
  have step : ∀ j (acc : Option Jac), (∀ A, acc = some A → RepJ a b A ((k / 2 ^ (j + 1)) • P)) →
      ∀ A', (acc.bind fun A => if k.testBit j then addJ N a (dblJ N a A) J
        else some (dblJ N a A)) = some A' → RepJ a b A' ((k / 2 ^ j) • P) := by
    intro j acc hacc A' hA'
    cases acc with
    | none => cases hA'
    | some A =>
      have hD := dbl_rep hd hN0 a b h2 A _ (hacc A rfl)
      have hq : k / 2 ^ (j + 1) = k / 2 ^ j / 2 := by
        rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      rw [Option.bind_some] at hA'
      rw [Nat.testBit_eq_decide_div_mod_eq] at hA'
      rw [hq] at hD
      split at hA'
      · rename_i hb
        simp only [decide_eq_true_eq] at hb
        have := add_rep hd hN0 a b h2 _ _ A' _ _ hD h hA'
        rw [← add_nsmul, ← succ_nsmul] at this
        rw [show k / 2 ^ j = (k / 2 ^ j / 2 + k / 2 ^ j / 2).succ by omega]
        exact this
      · rename_i hb
        simp only [decide_eq_true_eq] at hb
        cases hA'
        rw [← add_nsmul] at hD
        rw [show k / 2 ^ j = k / 2 ^ j / 2 + k / 2 ^ j / 2 by omega]
        exact hD
  have fold : ∀ m (acc : Option Jac), (∀ A, acc = some A → RepJ a b A ((k / 2 ^ m) • P)) →
      ∀ R, (List.range m).reverse.foldl (fun acc t => acc.bind fun A =>
        if k.testBit t then addJ N a (dblJ N a A) J else some (dblJ N a A)) acc = some R →
        RepJ a b R (k • P) := by
    intro m
    induction m with
    | zero =>
      intro acc hacc R hR
      simp only [List.range_zero, List.reverse_nil, List.foldl_nil] at hR
      have := hacc R hR
      simpa using this
    | succ m ih =>
      intro acc hacc R hR
      rw [List.range_succ, List.reverse_append] at hR
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.foldl_cons] at hR
      exact ih _ (step m acc hacc) R hR
  apply fold (Nat.log2 k + 1) _ _ R hR
  intro A hA
  cases hA
  rw [Nat.div_eq_of_lt Nat.lt_log2_self, zero_nsmul]
  show ((0 : ℕ) : ZMod ℓ) = 0
  exact Nat.cast_zero

end Sound

/-! ## The ECPP theorem -/

section Count
variable {ℓ : ℕ} [Fact ℓ.Prime] [NeZero ℓ] (a b : ℕ)

/-- `O ↦ none`, `(x, y) ↦ (x, y ≤ ℓ / 2)`: injective, so the curve has at most `2ℓ + 1` points. -/
def code : (E (ℓ := ℓ) a b).Point → Option (ZMod ℓ × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ ℓ / 2))

theorem code_inj (hodd : ℓ % 2 = 1) : Function.Injective (code (ℓ := ℓ) a b) := by
  intro P Q h
  cases P with
  | zero => cases Q with
    | zero => rfl
    | some => cases h
  | some x₁ y₁ hs₁ =>
    cases Q with
    | zero => cases h
    | some x₂ y₂ hs₂ =>
      simp only [code, Option.some.injEq, Prod.mk.injEq, decide_eq_decide] at h
      obtain ⟨rfl, hb⟩ := h
      have e1 := hs₁.1
      have e2 := hs₂.1
      rw [Affine.equation_iff] at e1 e2
      have hsq : (y₁ - y₂) * (y₁ + y₂) = 0 := by
        simp only [E, W] at e1 e2; linear_combination e1 - e2
      rcases mul_eq_zero.1 hsq with h | h
      · have := sub_eq_zero.1 h
        subst this; rfl
      · have hy : y₁ = -y₂ := by linear_combination h
        by_cases h0 : y₂ = 0
        · have : y₁ = y₂ := by rw [hy, h0, neg_zero]
          subst this; rfl
        · exfalso
          rw [hy, ZMod.neg_val, if_neg h0] at hb
          have hv := ZMod.val_lt y₂
          have hv0 : y₂.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
          omega

end Count

/-- One ECPP step. -/
def stepOk (N a b x y k q : ℕ) : Bool :=
  N % 2 == 1 && decide (1 < N) && Nat.gcd ((4 * a ^ 3 + 27 * b ^ 2) % N) N == 1 &&
    (y * y) % N == (x ^ 3 + a * x + b) % N && decide (4 * N < (q - 1) ^ 2) &&
    match smulJ N a k (x, y, 1) with
    | none => false
    | some Q => Nat.gcd Q.2.2 N == 1 &&
      match smulJ N a q Q with
      | none => false
      | some R => R.2.2 % N == 0

/-- **The ECPP theorem**: a successful step and the primality of `q` give the primality of `N`. -/
theorem prime_of_stepOk {N a b x y k q : ℕ} (h : stepOk N a b x y k q = true) (hq : q.Prime) :
    N.Prime := by
  unfold stepOk at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hodd, h1⟩, hdisc⟩, hon⟩, hbig⟩, hrest⟩ := h
  split at hrest
  · cases hrest
  rename_i Q hQ
  simp only [Bool.and_eq_true, beq_iff_eq] at hrest
  obtain ⟨hQ1, hrest⟩ := hrest
  split at hrest
  · cases hrest
  rename_i R hR
  simp only [beq_iff_eq] at hrest
  by_contra hnp
  have hℓ : N.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : N.minFac ^ 2 ≤ N := Nat.minFac_sq_le_self (by omega) hnp
  have hdvd : N.minFac ∣ N := Nat.minFac_dvd N
  generalize N.minFac = ℓ at hℓ hsq hdvd
  have hℓodd : ℓ % 2 = 1 := by
    rcases hℓ.eq_two_or_odd with e | o
    · subst e; obtain ⟨c, hc⟩ := hdvd; omega
    · exact o
  have hℓ2 : 2 < ℓ := by have := hℓ.two_le; omega
  haveI := Fact.mk hℓ
  haveI : NeZero ℓ := ⟨hℓ.ne_zero⟩
  have hN0 : 0 < N := by omega
  have h2ne : (2 : ZMod ℓ) ≠ 0 := two_ne hℓ2
  have hΔ : (E (ℓ := ℓ) a b).Δ ≠ 0 := by
    rw [W_Δ, φ_ofNat, φ_ofNat]
    have hc : ((4 * a ^ 3 + 27 * b ^ 2 : ℕ) : ZMod ℓ) ≠ 0 := by
      rw [← castMod hdvd]; exact cast_ne_zero_of_gcd hdvd hdisc
    push_cast at hc
    refine mul_ne_zero ?_ hc
    rw [show (-16 : ZMod ℓ) = -(2 ^ 4) by norm_num, neg_ne_zero]
    exact pow_ne_zero _ h2ne
  have heq : (E (ℓ := ℓ) a b).Equation (x : ZMod ℓ) (y : ZMod ℓ) := by
    rw [Affine.equation_iff]
    simp only [E, W, φ_ofNat]
    have := congrArg (fun n : ℕ => (n : ZMod ℓ)) hon
    simp only [castMod hdvd] at this
    push_cast at this
    linear_combination this
  have hns := (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 heq
  have hP0 : RepJ a b (x, y, 1) (.some _ _ hns) :=
    ⟨by simp, by simp, by simp⟩
  have hT := smulJ_rep hdvd hN0 a b hℓ2 k _ _ hP0 Q hQ
  have hT0 : k • (Affine.Point.some _ _ hns : (E (ℓ := ℓ) a b).Point) ≠ 0 :=
    fun e => cast_ne_zero_of_gcd hdvd hQ1 ((rep_zero_iff a b hT).2 e)
  have hR' := smulJ_rep hdvd hN0 a b hℓ2 q _ _ hT R hR
  have hqT := (rep_zero_iff a b hR').1 (cast_eq_zero_of_mod hdvd hrest)
  haveI := Fact.mk hq
  have hord := addOrderOf_eq_prime hqT hT0
  have hinj : Function.Injective (fun i : Fin q =>
      code (ℓ := ℓ) a b ((i : ℕ) • k • (Affine.Point.some _ _ hns : (E (ℓ := ℓ) a b).Point))) := by
    intro i j hij
    have := code_inj a b hℓodd hij
    apply Fin.ext
    exact nsmul_injOn_Iio_addOrderOf
      (x := k • (Affine.Point.some _ _ hns : (E (ℓ := ℓ) a b).Point))
      (by simp [hord]) (by simp [hord]) this
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin, Fintype.card_option, Fintype.card_prod, ZMod.card,
    Fintype.card_bool] at hcard
  have hle : q - 1 ≤ 2 * ℓ := by omega
  have := Nat.pow_le_pow_left hle 2
  rw [mul_pow] at this
  omega

/-- A certificate step: `N`, the curve `(a, b)`, the point `(x, y)`, the cofactor `k` and the
prime `q` of the next step. -/
structure Step where
  N : ℕ
  a : ℕ
  b : ℕ
  x : ℕ
  y : ℕ
  k : ℕ
  q : ℕ

/-- Every step passes, and each step's `q` is the next step's `N`. -/
def chainOk : List Step → Bool
  | [] => true
  | [s] => stepOk s.N s.a s.b s.x s.y s.k s.q
  | s :: t :: rest => stepOk s.N s.a s.b s.x s.y s.k s.q && s.q == t.N && chainOk (t :: rest)

/-- The `q` of the last step. -/
def lastQ : List Step → ℕ
  | [] => 0
  | [s] => s.q
  | _ :: t :: rest => lastQ (t :: rest)

theorem chain_head : ∀ (s : Step) (rest : List Step), chainOk (s :: rest) = true →
    (lastQ (s :: rest)).Prime → s.N.Prime
  | s, [], h, hq => prime_of_stepOk h hq
  | s, t :: rest, h, hq => by
    simp only [chainOk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hs, hst⟩, hrest⟩ := h
    have ht := chain_head t rest hrest hq
    rw [← hst] at ht
    exact prime_of_stepOk hs ht

end LeanTLSMath.ECPP
