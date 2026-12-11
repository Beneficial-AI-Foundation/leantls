import LeanTLS.EC
import LeanTLS.Curve.Pratt
import LeanTLS.Curve.Spec
/-!
# The point arithmetic in `LeanTLS.EC` computes the SEC 1 group law

For a curve whose `p` has the Fermat property (prime; `LeanTLS.Curve.Primes`), the Jacobian
`EC.Curve.double`, `EC.Curve.add`, `EC.Curve.smul` and `EC.Curve.toAffine` compute
`CurveSpec.add`, `CurveSpec.smul` and the affine coordinates:

* `Rep c P Q`: the Jacobian triple `P = (X, Y, Z)` (coordinates reduced mod `p`) stands for the
  point `Q`: `Z = 0` for `O`, and `X = x·Z²`, `Y = y·Z³` with `Z ≠ 0` for `(x, y)`;
* `double_rep`, `add_rep`: the code's doubling and addition, on representatives of points on
  the curve, return a representative of the SEC 1 sum, in every case of the rule list
  (`O`, `P + (-P)`, `y = 0`, doubling, the generic chord);
* `smul_rep`: `EC.Curve.smul k` returns a representative of `k·Q` (binary definition);
* `add_onCurve`, `smul_onCurve`: the group law keeps points on the curve;
* `toAffine_rep`: `toAffine` returns exactly the affine coordinates, `none` for `O`;
* `smul_eq_smulRep`: the binary `k·P` is `P + … + P`, given associativity of `add`.

The algebra is closed by `grind` (commutative-ring normalisation over `Fin p`).
-/
namespace LeanTLS.Curve
open CurveSpec Pratt EC

/-! ## `Nat` residues and `Fin p` -/

section Residues
variable {p : Nat} [NeZero p]

@[simp] theorem ofNat_val (x : Nat) : (Fin.ofNat p x).val = x % p := Fin.val_ofNat ..

theorem ofNat_mul (x y : Nat) : Fin.ofNat p (x * y % p) = Fin.ofNat p x * Fin.ofNat p y := by
  apply Fin.ext; simp [Fin.val_mul, Nat.mul_mod]

theorem ofNat_add (x y : Nat) : Fin.ofNat p ((x + y) % p) = Fin.ofNat p x + Fin.ofNat p y := by
  apply Fin.ext; simp [Fin.val_add, Nat.add_mod]

theorem ofNat_sub (x y : Nat) :
    Fin.ofNat p ((x + p - y % p) % p) = Fin.ofNat p x - Fin.ofNat p y := by
  apply Fin.ext
  have hp : 0 < p := Nat.pos_of_neZero p
  have hy : y % p < p := Nat.mod_lt _ hp
  simp only [ofNat_val, Fin.val_sub, Nat.mod_mod]
  have : x + p - y % p = x + (p - y % p) := by omega
  rw [this, Nat.add_comm (p - y % p), ← Nat.mod_add_mod x, Nat.add_comm]

theorem ofNat_pow (x e : Nat) : Fin.ofNat p (x ^ e % p) = Fin.ofNat p x ^ e := by
  apply Fin.ext; simp [Fin.val_pow, ← Nat.pow_mod]

theorem ofNat_lt_val (x : Nat) (h : x < p) : (Fin.ofNat p x).val = x := by
  simp [Nat.mod_eq_of_lt h]

theorem ofNat_inj {x y : Nat} (hx : x < p) (hy : y < p) : Fin.ofNat p x = Fin.ofNat p y ↔ x = y := by
  constructor
  · intro h; have := congrArg Fin.val h; rwa [ofNat_lt_val x hx, ofNat_lt_val y hy] at this
  · rintro rfl; rfl

theorem ofNat_eq_zero {x : Nat} (hx : x < p) : Fin.ofNat p x = 0 ↔ x = 0 := by
  have h0 : (0 : Fin p) = Fin.ofNat p 0 := rfl
  rw [h0, ofNat_inj hx (Nat.pos_of_neZero p)]

end Residues

section Code
variable (c : EC.Curve) [NeZero c.p]

theorem mul'_eq (x y : Nat) : Fin.ofNat c.p (c.mul' x y) = Fin.ofNat c.p x * Fin.ofNat c.p y :=
  ofNat_mul x y
theorem add'_eq (x y : Nat) : Fin.ofNat c.p (c.add' x y) = Fin.ofNat c.p x + Fin.ofNat c.p y :=
  ofNat_add x y
theorem sub'_eq (x y : Nat) : Fin.ofNat c.p (c.sub' x y) = Fin.ofNat c.p x - Fin.ofNat c.p y :=
  ofNat_sub x y
theorem mul'_lt (x y : Nat) : c.mul' x y < c.p := Nat.mod_lt _ (Nat.pos_of_neZero _)
theorem add'_lt (x y : Nat) : c.add' x y < c.p := Nat.mod_lt _ (Nat.pos_of_neZero _)
theorem sub'_lt (x y : Nat) : c.sub' x y < c.p := Nat.mod_lt _ (Nat.pos_of_neZero _)

end Code

section Lits
variable {p : Nat} [NeZero p]
theorem lit2 : Fin.ofNat p 2 = 2 := rfl
theorem lit3 : Fin.ofNat p 3 = 3 := rfl
theorem lit4 : Fin.ofNat p 4 = 4 := rfl
theorem lit8 : Fin.ofNat p 8 = 8 := rfl
end Lits


section Rearr
variable {p : Nat} [NeZero p] (x a b : Fin p)
theorem rearr2 : x * a ^ 2 * (b * b) = x * (a ^ 2 * b ^ 2) := by grind
theorem rearr2' : x * b ^ 2 * (a * a) = x * (a ^ 2 * b ^ 2) := by grind
theorem rearr3 : x * a ^ 3 * (b * (b * b)) = x * (a ^ 3 * b ^ 3) := by grind
theorem rearr3' : x * b ^ 3 * (a * (a * a)) = x * (a ^ 3 * b ^ 3) := by grind
end Rearr

/-! ## The field: inverses from the Fermat property -/

section Field
variable {p : Nat} [NeZero p] (hF : Fermat p) (h2 : 2 < p)
include hF h2

theorem inv_mul (x : Fin p) (hx : x ≠ 0) : x * inv x = 1 := by
  apply Fin.ext
  have hx' : x.val % p ≠ 0 := by
    rw [Nat.mod_eq_of_lt x.isLt]; intro h; exact hx (Fin.ext h)
  have := hF x.val hx'
  have he : p - 2 + 1 = p - 1 := by omega
  have h1 : ((1 : Fin p) : Nat) = 1 % p := rfl
  simp only [inv, Fin.val_mul, Fin.val_pow, h1]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ', Nat.succ_eq_add_one, he, this,
    Nat.mod_eq_of_lt (by omega)]

theorem mul_ne_zero {x y : Fin p} (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by
  intro h
  have hi := inv_mul hF h2 x hx
  have : y = inv x * (x * y) := by grind
  rw [h] at this; grind

theorem pow_ne_zero {x : Fin p} (hx : x ≠ 0) : ∀ k, x ^ k ≠ 0
  | 0 => by
    rw [Fin.pow_zero]; intro h; have := congrArg Fin.val h
    have h1 : ((1 : Fin p) : Nat) = 1 % p := rfl
    rw [h1, Nat.mod_eq_of_lt (by omega)] at this; simp at this
  | k + 1 => by rw [Fin.pow_succ]; exact mul_ne_zero hF h2 (pow_ne_zero hx k) hx

omit hF in
theorem two_ne_zero : (2 : Fin p) ≠ 0 := by
  intro h; have := congrArg Fin.val h
  have h1 : ((2 : Fin p) : Nat) = 2 % p := rfl
  rw [h1, Nat.mod_eq_of_lt h2] at this; simp at this

end Field

section SqP
variable {p : Nat} [NeZero p] (hF : Fermat p) (h2 : 2 < p)
include hF h2
theorem sq_eq_sq_p {u v : Fin p} (h : u ^ 2 = v ^ 2) (hne : u ≠ v) : u + v = 0 := by
  have : (u - v) * (u + v) = 0 := by grind
  rcases Classical.em (u + v = 0) with h0 | h0
  · exact h0
  · exact absurd this (mul_ne_zero hF h2 (fun h' => hne (by grind)) h0)
end SqP

/-! ## Jacobian representatives -/

/-- The Jacobian triple `P` (reduced coordinates) represents the point `Q`. -/
def Rep (c : EC.Curve) [NeZero c.p] (P : EC.Curve.Jac) (Q : Point c.p) : Prop :=
  P.1 < c.p ∧ P.2.1 < c.p ∧ P.2.2 < c.p ∧
  match Q with
  | .inf => P.2.2 = 0
  | .aff x y => P.2.2 ≠ 0 ∧ Fin.ofNat c.p P.1 = x * Fin.ofNat c.p P.2.2 ^ 2 ∧
      Fin.ofNat c.p P.2.1 = y * Fin.ofNat c.p P.2.2 ^ 3

section Group
variable (c : EC.Curve) [NeZero c.p] (hF : Fermat c.p) (h2 : 2 < c.p)

include h2 in
theorem rep_infinity : Rep c EC.Curve.infinity .inf :=
  ⟨by show 1 < c.p; omega, by show 1 < c.p; omega, by show 0 < c.p; omega, rfl⟩

include hF h2

theorem double_rep (P : EC.Curve.Jac) (Q : Point c.p) (hP : Rep c P Q) :
    Rep c (c.double P) (add (Fin.ofNat c.p c.a) Q Q) := by
  obtain ⟨X, Y, Z⟩ := P
  have hp0 := Nat.pos_of_neZero c.p
  cases Q with
  | inf =>
    obtain ⟨-, -, -, hZ⟩ := hP
    simp only at hZ; subst hZ
    simp only [EC.Curve.double, beq_self_eq_true, Bool.true_or, ↓reduceIte, add]
    exact rep_infinity c h2
  | aff x y =>
    obtain ⟨hX, hY, hZ, hZ0, hx, hy⟩ := hP
    simp only at hX hY hZ hZ0 hx hy
    have hzF : Fin.ofNat c.p Z ≠ 0 := by rw [Ne, ofNat_eq_zero hZ]; exact hZ0
    by_cases hY0 : Y = 0
    · subst hY0
      have hy0 : y = 0 := by
        have h3 := pow_ne_zero hF h2 hzF 3
        have : y * Fin.ofNat c.p Z ^ 3 = 0 := by rw [← hy]; rfl
        rcases Classical.em (y = 0) with h | hne
        · exact h
        · exact absurd this (mul_ne_zero hF h2 hne h3)
      simp only [EC.Curve.double, beq_self_eq_true, Bool.or_true, ↓reduceIte, add, hy0,
        Fin.add_zero]
      exact rep_infinity c h2
    · have hyF : Fin.ofNat c.p Y ≠ 0 := by rw [Ne, ofNat_eq_zero hY]; exact hY0
      have hy0 : y ≠ 0 := by rintro rfl; apply hyF; rw [hy]; grind
      have h2y : 2 * y ≠ 0 := mul_ne_zero hF h2 (two_ne_zero h2) hy0
      have hyy : y + y ≠ 0 := by grind
      have hw := inv_mul hF h2 (2 * y) h2y
      have hZ0' : (Z == 0) = false := by simp [hZ0]
      have hY0' : (Y == 0) = false := by simp [hY0]
      simp only [EC.Curve.double, hZ0', hY0', Bool.or_false, Bool.false_eq_true, ↓reduceIte,
        add, hyy]
      generalize inv (2 * y) = w at hw ⊢
      refine ⟨sub'_lt .., sub'_lt .., mul'_lt .., ?_, ?_, ?_⟩
      · rw [Ne, ← ofNat_eq_zero (mul'_lt ..), mul'_eq, mul'_eq]
        exact mul_ne_zero hF h2 (two_ne_zero h2) (mul_ne_zero hF h2 hyF hzF)
      all_goals
        simp only [mul'_eq, add'_eq, sub'_eq, lit2, lit3, lit4, lit8]
        generalize Fin.ofNat c.p X = X' at *
        generalize Fin.ofNat c.p Y = Y' at *
        generalize Fin.ofNat c.p Z = Z' at *
        generalize Fin.ofNat c.p c.a = a' at *
        subst hx hy
        grind

/-- Cancellation by a non-zero factor. -/
theorem mul_cancel {x y K : Fin c.p} (hK : K ≠ 0) : x * K = y * K ↔ x = y := by
  constructor
  · intro h
    have hw := inv_mul hF h2 K hK
    generalize inv K = w at hw
    grind
  · rintro rfl; rfl

theorem sq_eq_sq {u v : Fin c.p} (h : u ^ 2 = v ^ 2) (hne : u ≠ v) : u + v = 0 := by
  have : (u - v) * (u + v) = 0 := by grind
  rcases Classical.em (u + v = 0) with h0 | h0
  · exact h0
  · exact absurd this (mul_ne_zero hF h2 (fun h' => hne (by grind)) h0)

theorem add_rep (P₁ P₂ : EC.Curve.Jac) (Q₁ Q₂ : Point c.p) (hP₁ : Rep c P₁ Q₁) (hP₂ : Rep c P₂ Q₂)
    (o₁ : OnCurve (Fin.ofNat c.p c.a) (Fin.ofNat c.p c.b) Q₁)
    (o₂ : OnCurve (Fin.ofNat c.p c.a) (Fin.ofNat c.p c.b) Q₂) :
    Rep c (c.add P₁ P₂) (add (Fin.ofNat c.p c.a) Q₁ Q₂) := by
  obtain ⟨X₁, Y₁, Z₁⟩ := P₁
  obtain ⟨X₂, Y₂, Z₂⟩ := P₂
  cases Q₁ with
  | inf =>
    obtain ⟨-, -, -, hZ⟩ := hP₁
    simp only at hZ; subst hZ
    simp only [EC.Curve.add, beq_self_eq_true, ↓reduceIte, add]
    exact hP₂
  | aff x₁ y₁ =>
    obtain ⟨hX₁, hY₁, hZ₁, hZ₁0, hx₁, hy₁⟩ := hP₁
    simp only at hX₁ hY₁ hZ₁ hZ₁0 hx₁ hy₁
    have hz₁' : (Z₁ == 0) = false := by simp [hZ₁0]
    have hz₁F : Fin.ofNat c.p Z₁ ≠ 0 := by rw [Ne, ofNat_eq_zero hZ₁]; exact hZ₁0
    cases Q₂ with
    | inf =>
      obtain ⟨-, -, -, hZ⟩ := hP₂
      simp only at hZ; subst hZ
      simp only [EC.Curve.add, hz₁', beq_self_eq_true, ↓reduceIte, add, Bool.false_eq_true]
      exact ⟨hX₁, hY₁, hZ₁, hZ₁0, hx₁, hy₁⟩
    | aff x₂ y₂ =>
      obtain ⟨hX₂, hY₂, hZ₂, hZ₂0, hx₂, hy₂⟩ := hP₂
      simp only at hX₂ hY₂ hZ₂ hZ₂0 hx₂ hy₂
      have hz₂' : (Z₂ == 0) = false := by simp [hZ₂0]
      have hz₂F : Fin.ofNat c.p Z₂ ≠ 0 := by rw [Ne, ofNat_eq_zero hZ₂]; exact hZ₂0
      simp only [OnCurve] at o₁ o₂
      have hK2 : Fin.ofNat c.p Z₁ ^ 2 * Fin.ofNat c.p Z₂ ^ 2 ≠ 0 :=
        mul_ne_zero hF h2 (pow_ne_zero hF h2 hz₁F 2) (pow_ne_zero hF h2 hz₂F 2)
      have hK3 : Fin.ofNat c.p Z₁ ^ 3 * Fin.ofNat c.p Z₂ ^ 3 ≠ 0 :=
        mul_ne_zero hF h2 (pow_ne_zero hF h2 hz₁F 3) (pow_ne_zero hF h2 hz₂F 3)
      -- `u₁ = u₂ ↔ x₁ = x₂`, `s₁ = s₂ ↔ y₁ = y₂`
      have hu : (c.mul' X₁ (c.mul' Z₂ Z₂) == c.mul' X₂ (c.mul' Z₁ Z₁)) = decide (x₁ = x₂) := by
        have : c.mul' X₁ (c.mul' Z₂ Z₂) = c.mul' X₂ (c.mul' Z₁ Z₁) ↔ x₁ = x₂ := by
          rw [← ofNat_inj (mul'_lt ..) (mul'_lt ..), mul'_eq, mul'_eq, mul'_eq, mul'_eq, hx₁, hx₂,
            rearr2, rearr2', mul_cancel c hF h2 hK2]
        by_cases h : x₁ = x₂ <;> simp [h, this]
      have hs : (c.mul' Y₁ (c.mul' Z₂ (c.mul' Z₂ Z₂)) == c.mul' Y₂ (c.mul' Z₁ (c.mul' Z₁ Z₁))) =
          decide (y₁ = y₂) := by
        have : c.mul' Y₁ (c.mul' Z₂ (c.mul' Z₂ Z₂)) = c.mul' Y₂ (c.mul' Z₁ (c.mul' Z₁ Z₁)) ↔
            y₁ = y₂ := by
          rw [← ofNat_inj (mul'_lt ..) (mul'_lt ..), mul'_eq, mul'_eq, mul'_eq, mul'_eq, mul'_eq,
            mul'_eq, hy₁, hy₂, rearr3, rearr3', mul_cancel c hF h2 hK3]
        by_cases h : y₁ = y₂ <;> simp [h, this]
      by_cases hxx : x₁ = x₂
      · subst hxx
        by_cases hyy : y₁ = y₂
        · subst hyy
          simp only [EC.Curve.add, hz₁', hz₂', Bool.false_eq_true, ↓reduceIte, hu, hs,
            decide_true]
          exact double_rep c hF h2 _ (.aff x₁ y₁) ⟨hX₁, hY₁, hZ₁, hZ₁0, hx₁, hy₁⟩
        · have h0 : y₁ + y₂ = 0 := sq_eq_sq c hF h2 (by rw [o₁, o₂]) hyy
          simp only [EC.Curve.add, hz₁', hz₂', Bool.false_eq_true, ↓reduceIte, hu, hs,
            decide_true, hyy, decide_false, add, h0]
          exact rep_infinity c h2
      · have hd : x₂ - x₁ ≠ 0 := fun h => hxx (by grind)
        have hw := inv_mul hF h2 (x₂ - x₁) hd
        simp only [EC.Curve.add, hz₁', hz₂', Bool.false_eq_true, ↓reduceIte, hu, hxx,
          decide_false, add]
        generalize inv (x₂ - x₁) = w at hw ⊢
        refine ⟨sub'_lt .., sub'_lt .., mul'_lt .., ?_, ?_, ?_⟩
        · rw [Ne, ← ofNat_eq_zero (mul'_lt ..), mul'_eq, mul'_eq, sub'_eq, mul'_eq, mul'_eq,
            mul'_eq, mul'_eq, hx₁, hx₂]
          have : (x₂ * Fin.ofNat c.p Z₂ ^ 2 * (Fin.ofNat c.p Z₁ * Fin.ofNat c.p Z₁) -
              x₁ * Fin.ofNat c.p Z₁ ^ 2 * (Fin.ofNat c.p Z₂ * Fin.ofNat c.p Z₂)) =
              (x₂ - x₁) * (Fin.ofNat c.p Z₁ ^ 2 * Fin.ofNat c.p Z₂ ^ 2) := by grind
          rw [this]
          exact mul_ne_zero hF h2 (mul_ne_zero hF h2 hd hK2) (mul_ne_zero hF h2 hz₁F hz₂F)
        all_goals
          simp only [mul'_eq, add'_eq, sub'_eq, lit2, lit3, lit4, lit8]
          generalize Fin.ofNat c.p X₁ = X₁' at *
          generalize Fin.ofNat c.p Y₁ = Y₁' at *
          generalize Fin.ofNat c.p Z₁ = Z₁' at *
          generalize Fin.ofNat c.p X₂ = X₂' at *
          generalize Fin.ofNat c.p Y₂ = Y₂' at *
          generalize Fin.ofNat c.p Z₂ = Z₂' at *
          subst hx₁ hy₁ hx₂ hy₂
          grind
end Group

/-! ## The group law keeps points on the curve; scalar multiplication -/

section Spec
variable {p : Nat} [NeZero p] (hF : Fermat p) (h2 : 2 < p) (a b : Fin p)
include hF h2

omit hF h2 in
theorem add_inf (P : Point p) : add a P .inf = P := by cases P <;> rfl

theorem add_onCurve (P Q : Point p) (hP : OnCurve a b P) (hQ : OnCurve a b Q) :
    OnCurve a b (add a P Q) := by
  cases P with
  | inf => exact hQ
  | aff x₁ y₁ =>
    cases Q with
    | inf => exact hP
    | aff x₂ y₂ =>
      simp only [OnCurve] at hP hQ
      simp only [add]
      by_cases hx : x₁ = x₂
      · subst hx
        by_cases hy : y₁ + y₂ = 0
        · simp only [↓reduceIte, hy]; trivial
        · have hyy : y₁ = y₂ := by
            rcases Classical.em (y₁ = y₂) with h | h
            · exact h
            · exact absurd (sq_eq_sq_p hF h2 (by rw [hP, hQ]) h) hy
          subst hyy
          have h2y : 2 * y₁ ≠ 0 := fun h => hy (by grind)
          have hw := inv_mul hF h2 (2 * y₁) h2y
          simp only [↓reduceIte, hy, OnCurve]
          generalize inv (2 * y₁) = w at hw ⊢
          grind
      · have hd : x₂ - x₁ ≠ 0 := fun h => hx (by grind)
        have hw := inv_mul hF h2 (x₂ - x₁) hd
        simp only [hx, ↓reduceIte, OnCurve]
        generalize inv (x₂ - x₁) = w at hw ⊢
        grind

theorem smul_onCurve (P : Point p) (hP : OnCurve a b P) : ∀ k, OnCurve a b (smul a k P) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [smul]
    by_cases hk : k = 0
    · simp only [hk, ↓reduceIte]; trivial
    · simp only [hk, ↓reduceIte]
      have hQ := ih (k / 2) (by omega)
      have hD := add_onCurve hF h2 a b _ _ hQ hQ
      split
      · exact add_onCurve hF h2 a b _ _ hD hP
      · exact hD

/-- **Scalar multiplication is repeated addition**, given that `add` is associative on the
curve (true for every elliptic curve; not proved here). -/
theorem smul_eq_smulRep
    (assoc : ∀ P Q R : Point p, OnCurve a b P → OnCurve a b Q → OnCurve a b R →
      add a (add a P Q) R = add a P (add a Q R))
    (P : Point p) (hP : OnCurve a b P) : ∀ k, smul a k P = smulRep a k P := by
  have onRep : ∀ k, OnCurve a b (smulRep a k P) := by
    intro k; induction k with
    | zero => trivial
    | succ k ih => exact add_onCurve hF h2 a b _ _ ih hP
  have repAdd : ∀ m n, smulRep a (m + n) P = add a (smulRep a m P) (smulRep a n P) := by
    intro m n; induction n with
    | zero => simp [smulRep, add_inf]
    | succ n ih =>
      rw [← Nat.add_assoc, smulRep, ih, smulRep, assoc _ _ _ (onRep m) (onRep n) hP]
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [smul]
    by_cases hk : k = 0
    · simp [hk, smulRep]
    · simp only [hk, ↓reduceIte, ih (k / 2) (by omega), ← repAdd]
      split
      · rw [← smulRep]; congr 1; omega
      · congr 1; omega
end Spec

/-! ## Scalar multiplication and affine coordinates in the code -/

/-- The affine coordinates of a point as natural numbers, `none` for `O`. -/
def affineOf {p : Nat} : Point p → Option (Nat × Nat)
  | .inf => none
  | .aff x y => some (x.val, y.val)

section Smul
variable (c : EC.Curve) [NeZero c.p] (hF : Fermat c.p) (h2 : 2 < c.p)
include hF h2

/-- **`EC.Curve.smul` computes `k·Q`** (on a representative of a point on the curve). -/
theorem smul_rep (pt : EC.Curve.Jac) (Q : Point c.p) (hP : Rep c pt Q)
    (hQ : OnCurve (Fin.ofNat c.p c.a) (Fin.ofNat c.p c.b) Q) (k : Nat) :
    Rep c (c.smul k pt) (smul (Fin.ofNat c.p c.a) k Q) := by
  have step : ∀ j acc, Rep c acc (smul (Fin.ofNat c.p c.a) (k / 2 ^ (j + 1)) Q) →
      Rep c (c.varStep pt acc (k.testBit j)) (smul (Fin.ofNat c.p c.a) (k / 2 ^ j) Q) := by
    intro j acc hacc
    have hk2 : k / 2 ^ (j + 1) = k / 2 ^ j / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
    rw [hk2] at hacc
    rw [Nat.testBit_eq_decide_div_mod_eq, smul]
    by_cases h0 : k / 2 ^ j = 0
    · have hd := double_rep c hF h2 acc _ hacc
      rw [h0, Nat.zero_div, smul] at hd
      simp only [↓reduceIte, add] at hd
      simp only [h0, Nat.zero_mod, ↓reduceIte, EC.Curve.varStep, Nat.zero_ne_one, decide_false,
        Bool.false_eq_true]
      exact hd
    · have hd := double_rep c hF h2 acc _ hacc
      have hon := smul_onCurve hF h2 _ (Fin.ofNat c.p c.b) Q hQ (k / 2 ^ j / 2)
      simp only [h0, ↓reduceIte, EC.Curve.varStep]
      by_cases hb : k / 2 ^ j % 2 = 1
      · simp only [hb, decide_true, ↓reduceIte]
        exact add_rep c hF h2 _ _ _ _ hd hP (add_onCurve hF h2 _ _ _ _ hon hon) hQ
      · simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte]
        exact hd
  have fold : ∀ m acc, Rep c acc (smul (Fin.ofNat c.p c.a) (k / 2 ^ m) Q) →
      Rep c ((List.range m).reverse.foldl (fun acc t => c.varStep pt acc (k.testBit t)) acc)
        (smul (Fin.ofNat c.p c.a) k Q) := by
    intro m
    induction m with
    | zero => intro acc h; simpa using h
    | succ m ih =>
      intro acc h
      rw [List.range_succ, List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.foldl_cons]
      exact ih _ (step m acc h)
  rw [EC.Curve.smul_eq_fold]
  apply fold
  have h0 : k / 2 ^ (Nat.log2 k + 1) = 0 := Nat.div_eq_of_lt Nat.lt_log2_self
  rw [h0, smul]
  simp only [↓reduceIte]
  exact rep_infinity c h2

omit hF h2 in
theorem eq_val_of_ofNat {v : Nat} {x : Fin c.p} (hv : v < c.p) (h : Fin.ofNat c.p v = x) :
    v = x.val := by
  rw [← h, ofNat_lt_val v hv]

/-- **`toAffine` returns exactly the affine coordinates** (`none` for `O`). -/
theorem toAffine_rep (P : EC.Curve.Jac) (Q : Point c.p) (hP : Rep c P Q) :
    c.toAffine P = affineOf Q := by
  obtain ⟨X, Y, Z⟩ := P
  cases Q with
  | inf =>
    obtain ⟨-, -, -, hZ⟩ := hP
    simp only at hZ; subst hZ
    simp [EC.Curve.toAffine, affineOf]
  | aff x y =>
    obtain ⟨hX, hY, hZ, hZ0, hx, hy⟩ := hP
    simp only [affineOf] at hX hY hZ hZ0 hx hy ⊢
    have hzF : Fin.ofNat c.p Z ≠ 0 := by rw [Ne, ofNat_eq_zero hZ]; exact hZ0
    have hzm : (Z % c.p == 0) = false := by simp [Nat.mod_eq_of_lt hZ, hZ0]
    have hzi : Fin.ofNat c.p (c.inv Z) = inv (Fin.ofNat c.p Z) := by
      simp only [EC.Curve.inv, RSA.powMod_eq, ofNat_pow]; rfl
    have hw := inv_mul hF h2 _ hzF
    simp only [EC.Curve.toAffine, hzm, Bool.false_eq_true, ↓reduceIte, Option.some.injEq,
      Prod.mk.injEq]
    constructor
    · apply eq_val_of_ofNat c (mul'_lt ..)
      rw [mul'_eq, mul'_eq, hzi, hx]
      generalize inv (Fin.ofNat c.p Z) = w at hw ⊢
      generalize Fin.ofNat c.p Z = Z' at *
      grind
    · apply eq_val_of_ofNat c (mul'_lt ..)
      rw [mul'_eq, mul'_eq, mul'_eq, hzi, hy]
      generalize inv (Fin.ofNat c.p Z) = w at hw ⊢
      generalize Fin.ofNat c.p Z = Z' at *
      grind

end Smul

end LeanTLS.Curve
