import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Finite.Basic
import LeanTLS.Curve.Props
/-!
# The specification's group law is Mathlib's elliptic-curve group

`LeanTLS.CurveSpec.add` (SEC 1 §2.2.1, over `Fin p`) is transported to Mathlib's
`WeierstrassCurve.Affine.Point` over `ZMod p` (`y² = x³ + a·x + b`, nonsingular when
`Δ = -16(4a³ + 27b²) ≠ 0`) by `ψ`, which sends `O` to `0` and `(x, y)` to the point with the same
residues. For a prime `p > 2`:

* `ψ_add`: `ψ (P + Q) = ψ P + ψ Q` for points on the curve (the specification's rule list is
  Mathlib's addition, case by case);
* `ψ_inj`: `ψ` is injective on points on the curve;
* `add_assoc'`: hence the specification's `add` is associative on the curve (`AddCommGroup`
  instance on `W.Point`);
* `ψ_smul`, `smul_eq_smulRep'`, `smul_add'`, `smul_mul'`: scalar multiplication by the binary
  expansion is `k • P`, without the associativity hypothesis of `Curve.Props.smul_eq_smulRep`.

This library (`LeanTLSMath`) is used for proofs only; no executable imports it.
-/
namespace LeanTLSMath
open LeanTLS LeanTLS.CurveSpec WeierstrassCurve

/-! ## `Fin p` and `ZMod p` -/

section Field
variable {p : ℕ} [NeZero p]

/-- The residue of `x : Fin p` in `ZMod p`. -/
def φ (x : Fin p) : ZMod p := (x.val : ZMod p)

theorem φ_add (x y : Fin p) : φ (x + y) = φ x + φ y := by
  simp only [φ, Fin.val_add, ZMod.natCast_mod, Nat.cast_add]

theorem φ_mul (x y : Fin p) : φ (x * y) = φ x * φ y := by
  simp only [φ, Fin.val_mul, ZMod.natCast_mod, Nat.cast_mul]

theorem φ_sub (x y : Fin p) : φ (x - y) = φ x - φ y := by
  simp only [φ, Fin.coe_sub, ZMod.natCast_mod, Nat.cast_add, Nat.cast_sub y.isLt.le,
    ZMod.natCast_self]
  ring

theorem φ_pow (x : Fin p) (n : ℕ) : φ (x ^ n) = φ x ^ n := by
  simp only [φ, Fin.val_pow, ZMod.natCast_mod, Nat.cast_pow]

theorem φ_ofNat (n : ℕ) : φ (Fin.ofNat p n) = (n : ZMod p) := by
  simp only [φ, Fin.val_ofNat, ZMod.natCast_mod]

theorem φ_lit (n : ℕ) [n.AtLeastTwo] : φ (OfNat.ofNat n : Fin p) = (OfNat.ofNat n : ZMod p) := by
  show φ (Fin.ofNat p n) = _
  rw [φ_ofNat]; rfl

theorem φ_zero : φ (0 : Fin p) = 0 := by simp [φ]

theorem φ_two : φ (2 : Fin p) = 2 := by
  show ((Fin.ofNat p 2).val : ZMod p) = 2
  rw [Fin.val_ofNat, ZMod.natCast_mod]; norm_num

theorem φ_three : φ (3 : Fin p) = 3 := by
  show ((Fin.ofNat p 3).val : ZMod p) = 3
  rw [Fin.val_ofNat, ZMod.natCast_mod]; norm_num

theorem two_ne (h2 : 2 < p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact absurd (Nat.le_of_dvd (by norm_num) this) (by omega)

theorem φ_inj {x y : Fin p} (h : φ x = φ y) : x = y := by
  unfold φ at h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h
  exact Fin.ext h

theorem φ_ne {x y : Fin p} (h : x ≠ y) : φ x ≠ φ y := fun e => h (φ_inj e)

theorem φ_inv [Fact p.Prime] (h2 : 2 < p) (x : Fin p) : φ (inv x) = (φ x)⁻¹ := by
  unfold inv
  rw [φ_pow]
  by_cases hx : φ x = 0
  · rw [hx, inv_zero, zero_pow (by omega)]
  · apply eq_inv_of_mul_eq_one_left
    rw [← pow_succ, show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one hx]

end Field

/-- Fermat's little theorem in the form `LeanTLS.Pratt.Fermat`, for every prime. -/
theorem fermat_of_prime {p : ℕ} (hp : p.Prime) : Pratt.Fermat p := by
  haveI := Fact.mk hp
  intro z hz
  have h0 : (z : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => hz (Nat.mod_eq_zero_of_dvd h)
  have e : ((z ^ (p - 1) : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
    rw [Nat.cast_pow, Nat.cast_one]; exact ZMod.pow_card_sub_one_eq_one h0
  rw [ZMod.natCast_eq_natCast_iff'] at e
  rw [e, Nat.mod_eq_of_lt hp.one_lt]

/-- `LeanTLS.Pratt.IsPrime` is `Nat.Prime`. -/
theorem isPrime_iff {n : ℕ} : Pratt.IsPrime n ↔ n.Prime := by
  rw [Nat.prime_def]; rfl

/-! ## The curve -/

section Curve
variable {p : ℕ} [NeZero p] [Fact p.Prime] (a b : Fin p)

/-- `y² = x³ + a·x + b` over `ZMod p` as a Mathlib Weierstrass curve. -/
def W : WeierstrassCurve.Affine (ZMod p) :=
  { a₁ := 0, a₂ := 0, a₃ := 0, a₄ := φ a, a₆ := φ b }

theorem W_Δ : (W a b).Δ = -16 * (4 * φ a ^ 3 + 27 * φ b ^ 2) := by
  simp only [W, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  ring

theorem W_negY (x y : ZMod p) : (W a b).negY x y = -y := by
  simp only [Affine.negY, W]; ring

theorem onCurve_iff (x y : Fin p) : OnCurve a b (.aff x y) ↔ (W a b).Equation (φ x) (φ y) := by
  rw [Affine.equation_iff]
  simp only [OnCurve, W]
  constructor
  · intro h
    have := congrArg φ h
    simp only [φ_add, φ_mul, φ_pow] at this
    linear_combination this
  · intro h
    apply φ_inj
    simp only [φ_add, φ_mul, φ_pow]
    linear_combination h

open Classical in
/-- The specification's points into Mathlib's: `O ↦ 0`, `(x, y) ↦ (φ x, φ y)` when that point is
nonsingular (every point on the curve is, when `Δ ≠ 0`). -/
noncomputable def ψ : Point p → (W a b).Point
  | .inf => 0
  | .aff x y => if h : (W a b).Nonsingular (φ x) (φ y) then .some _ _ h else 0

theorem ψ_inf : ψ a b .inf = 0 := rfl

theorem ψ_aff (x y : Fin p) (X Y : ZMod p) (hX : φ x = X) (hY : φ y = Y)
    (h : (W a b).Nonsingular X Y) : ψ a b (.aff x y) = .some X Y h := by
  subst hX hY
  simp only [ψ, dif_pos h]

variable {a b} (hΔ : (W a b).Δ ≠ 0)
include hΔ

theorem nonsingular_of_onCurve {x y : Fin p} (h : OnCurve a b (.aff x y)) :
    (W a b).Nonsingular (φ x) (φ y) :=
  (Affine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).1 ((onCurve_iff a b x y).1 h)

theorem onCurve_of_nonsingular {x y : Fin p} (h : (W a b).Nonsingular (φ x) (φ y)) :
    OnCurve a b (.aff x y) :=
  (onCurve_iff a b x y).2 h.1

variable (h2 : 2 < p)
include h2

/-- **SEC 1 §2.2.1's addition is Mathlib's** on points of the curve. -/
theorem ψ_add (P Q : Point p) (hP : OnCurve a b P) (hQ : OnCurve a b Q) :
    ψ a b (add a P Q) = ψ a b P + ψ a b Q := by
  cases P with
  | inf => simp only [add, ψ_inf, zero_add]
  | aff x₁ y₁ =>
    cases Q with
    | inf => rw [Curve.add_inf, ψ_inf, add_zero]
    | aff x₂ y₂ =>
      have n₁ := nonsingular_of_onCurve hΔ hP
      have n₂ := nonsingular_of_onCurve hΔ hQ
      rw [ψ_aff a b x₁ y₁ _ _ rfl rfl n₁, ψ_aff a b x₂ y₂ _ _ rfl rfl n₂]
      by_cases hx : x₁ = x₂
      · subst hx
        by_cases hy : y₁ + y₂ = 0
        · have e : φ y₁ = (W a b).negY (φ x₁) (φ y₂) := by
            rw [W_negY]; have := congrArg φ hy; rw [φ_add, φ_zero] at this
            linear_combination this
          rw [Affine.Point.add_of_Y_eq rfl e]
          simp only [add, ↓reduceIte, hy, ψ_inf]
        · have hyy : y₁ = y₂ := by
            have e1 := n₁.1; have e2 := n₂.1
            rw [Affine.equation_iff] at e1 e2
            simp only [W] at e1 e2
            have hs : φ y₁ + φ y₂ ≠ 0 := by
              rw [← φ_add, ← φ_zero]; exact φ_ne hy
            apply φ_inj
            have : (φ y₁ - φ y₂) * (φ y₁ + φ y₂) = 0 := by linear_combination e1 - e2
            rcases mul_eq_zero.1 this with h | h
            · exact sub_eq_zero.1 h
            · exact absurd h hs
          subst hyy
          have hy0 : φ y₁ ≠ (W a b).negY (φ x₁) (φ y₁) := by
            rw [W_negY]; intro h
            apply hy; apply φ_inj; rw [φ_add, φ_zero]; linear_combination h
          rw [Affine.Point.add_of_Y_ne hy0]
          simp only [add, ↓reduceIte, hy]
          have hyne : φ y₁ ≠ 0 := fun h => hy0 (by rw [W_negY, h, neg_zero])
          have h2ne : (2 : ZMod p) ≠ 0 := two_ne h2
          have h4ne : (4 : ZMod p) ≠ 0 := by
            rw [show (4 : ZMod p) = 2 * 2 by norm_num]; exact mul_ne_zero h2ne h2ne
          have ht : φ (2 : Fin p) ≠ 0 := by rw [φ_two]; exact h2ne
          have hyy : φ y₁ + φ y₁ ≠ 0 := by rw [← two_mul]; exact mul_ne_zero h2ne hyne
          apply ψ_aff
          · rw [Affine.slope_of_Y_ne rfl hy0, W_negY]
            simp only [Affine.addX]
            simp only [W, φ_sub, φ_mul, φ_pow, φ_add, φ_inv h2, sub_neg_eq_add]
            rw [φ_two, φ_three]
            field_simp
            ring_nf
            field_simp
            ring
          · rw [Affine.slope_of_Y_ne rfl hy0, W_negY]
            simp only [Affine.addY, W_negY, Affine.negAddY, Affine.addX]
            simp only [W, φ_sub, φ_mul, φ_pow, φ_add, φ_inv h2, sub_neg_eq_add]
            rw [φ_two, φ_three]
            field_simp
            ring_nf
            field_simp
            ring
      · have hX := φ_ne hx
        rw [Affine.Point.add_of_X_ne hX]
        simp only [add, hx, ↓reduceIte]
        have hd : φ x₂ - φ x₁ ≠ 0 := fun h => hX (by linear_combination -h)
        have hd' : φ x₁ - φ x₂ ≠ 0 := fun h => hX (by linear_combination h)
        apply ψ_aff
        · rw [Affine.slope_of_X_ne hX]
          simp only [Affine.addX, W, φ_sub, φ_mul, φ_pow, φ_inv h2]
          field_simp
          ring
        · rw [Affine.slope_of_X_ne hX]
          simp only [Affine.addY, W_negY, Affine.negAddY, Affine.addX]
          simp only [W, φ_sub, φ_mul, φ_pow, φ_inv h2]
          field_simp
          ring

omit h2 in
/-- `ψ` is injective on the points of the curve. -/
theorem ψ_inj {P Q : Point p} (hP : OnCurve a b P) (hQ : OnCurve a b Q) (h : ψ a b P = ψ a b Q) :
    P = Q := by
  cases P with
  | inf =>
    cases Q with
    | inf => rfl
    | aff x y =>
      rw [ψ_inf, ψ_aff a b x y _ _ rfl rfl (nonsingular_of_onCurve hΔ hQ)] at h
      exact absurd h.symm (Affine.Point.some_ne_zero _)
  | aff x₁ y₁ =>
    rw [ψ_aff a b x₁ y₁ _ _ rfl rfl (nonsingular_of_onCurve hΔ hP)] at h
    cases Q with
    | inf => exact absurd h (Affine.Point.some_ne_zero _)
    | aff x₂ y₂ =>
      rw [ψ_aff a b x₂ y₂ _ _ rfl rfl (nonsingular_of_onCurve hΔ hQ)] at h
      simp only [Affine.Point.some.injEq] at h
      rw [φ_inj h.1, φ_inj h.2]

theorem onCurve_add {P Q : Point p} (hP : OnCurve a b P) (hQ : OnCurve a b Q) :
    OnCurve a b (add a P Q) :=
  Curve.add_onCurve (fermat_of_prime Fact.out) h2 a b P Q hP hQ

/-- **The specification's addition is associative** on the curve (from Mathlib's group). -/
theorem add_assoc' {P Q R : Point p} (hP : OnCurve a b P) (hQ : OnCurve a b Q)
    (hR : OnCurve a b R) : add a (add a P Q) R = add a P (add a Q R) := by
  apply ψ_inj hΔ (onCurve_add hΔ h2 (onCurve_add hΔ h2 hP hQ) hR)
    (onCurve_add hΔ h2 hP (onCurve_add hΔ h2 hQ hR))
  rw [ψ_add hΔ h2 _ _ (onCurve_add hΔ h2 hP hQ) hR, ψ_add hΔ h2 _ _ hP hQ,
    ψ_add hΔ h2 _ _ hP (onCurve_add hΔ h2 hQ hR), ψ_add hΔ h2 _ _ hQ hR, add_assoc]

theorem smul_on {P : Point p} (hP : OnCurve a b P) (k : ℕ) : OnCurve a b (smul a k P) :=
  Curve.smul_onCurve (fermat_of_prime Fact.out) h2 a b P hP k

/-- **Scalar multiplication by the binary expansion is `k • P`** in Mathlib's group. -/
theorem ψ_smul {P : Point p} (hP : OnCurve a b P) (k : ℕ) : ψ a b (smul a k P) = k • ψ a b P := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [smul]
    by_cases hk : k = 0
    · simp [hk, ψ_inf]
    · have hQ := smul_on hΔ h2 hP (k / 2)
      simp only [hk, ↓reduceIte]
      have hD := ψ_add hΔ h2 _ _ hQ hQ
      rw [ih (k / 2) (by omega)] at hD
      split
      · rw [ψ_add hΔ h2 _ _ (onCurve_add hΔ h2 hQ hQ) hP, hD, ← add_nsmul, ← succ_nsmul]
        congr 1; omega
      · rw [hD, ← add_nsmul]; congr 1; omega

/-- `smul` equals repeated addition, with no hypothesis (compare `Curve.smul_eq_smulRep`). -/
theorem smul_eq_smulRep' {P : Point p} (hP : OnCurve a b P) (k : ℕ) :
    smul a k P = smulRep a k P :=
  Curve.smul_eq_smulRep (fermat_of_prime Fact.out) h2 a b
    (fun _ _ _ hP hQ hR => add_assoc' hΔ h2 hP hQ hR) P hP k

theorem smul_add' {P : Point p} (hP : OnCurve a b P) (m n : ℕ) :
    smul a (m + n) P = add a (smul a m P) (smul a n P) := by
  apply ψ_inj hΔ (smul_on hΔ h2 hP _) (onCurve_add hΔ h2 (smul_on hΔ h2 hP _) (smul_on hΔ h2 hP _))
  rw [ψ_add hΔ h2 _ _ (smul_on hΔ h2 hP _) (smul_on hΔ h2 hP _), ψ_smul hΔ h2 hP,
    ψ_smul hΔ h2 hP, ψ_smul hΔ h2 hP, add_nsmul]

theorem smul_mul' {P : Point p} (hP : OnCurve a b P) (m n : ℕ) :
    smul a (m * n) P = smul a m (smul a n P) := by
  apply ψ_inj hΔ (smul_on hΔ h2 hP _) (smul_on hΔ h2 (smul_on hΔ h2 hP _) _)
  rw [ψ_smul hΔ h2 hP, ψ_smul hΔ h2 (smul_on hΔ h2 hP _), ψ_smul hΔ h2 hP, mul_comm, mul_nsmul]

end Curve

end LeanTLSMath
