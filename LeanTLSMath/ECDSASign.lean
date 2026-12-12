import LeanTLSMath.ECPP
import LeanTLSMath.P521
import LeanTLS.Sign
/-!
# ECDSA signing is correct: every signature the signer outputs verifies (SEC 1 §4.1.3/§4.1.4)

* `order_P256/P384/P521`: `n·G = O` in the specification's group (`ECPP.smulJ` run by the kernel,
  read through `ECPP.smulJ_rep` and the bridge `ψ`);
* `ecdsaSign_verifies`: for a curve with prime `p`, prime `n`, `Δ ≠ 0` and `n·G = O`, every
  `(r, s)` that `Sign.ecdsaSign c d digest` returns satisfies SEC 1 §4.1.4 (`VerifyC`) for the
  public key `Q = d·G`, for every private key `d` and digest (the nonce is RFC 6979's, in
  `[1, n-1]`; the signer refuses `r = 0` and `s = 0`);
* `ecdsaSign_P256/P384/P521`: the same as `CurveSpec.Verify` on the standard's parameters.

The proof uses the group law (associativity, `smul_add'`, `smul_mul'` from `LeanTLSMath.Bridge`)
and the current implementation lemmas (`ecdsaSign_eq_ref`, `smul_rep`, `toAffine_rep`).
-/
namespace LeanTLSMath.ECDSA
open LeanTLS LeanTLS.Curve LeanTLS.CurveSpec LeanTLS.Der LeanTLSMath LeanTLSMath.ECPP

theorem Δ_ne {p : ℕ} [NeZero p] [Fact p.Prime] (a b : ℕ) (h2 : 2 < p)
    (h : (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0) : (W (Fin.ofNat p a) (Fin.ofNat p b)).Δ ≠ 0 := by
  rw [W_Δ, φ_ofNat, φ_ofNat]
  have hc : ((4 * a ^ 3 + 27 * b ^ 2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun hd => h (Nat.mod_eq_zero_of_dvd hd)
  push_cast at hc
  refine mul_ne_zero ?_ hc
  rw [show (-16 : ZMod p) = -(2 ^ 4) by norm_num, neg_ne_zero]
  exact pow_ne_zero _ (two_ne h2)

theorem smul_inf {p : ℕ} [NeZero p] (a : Fin p) (k : ℕ) : smul a k (.inf : Point p) = .inf := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rw [smul]
    split
    · rfl
    · rw [ih (k / 2) (by omega)]
      split <;> rfl

section Generic
variable (c : EC.Curve) [NeZero c.p] [Fact c.p.Prime] (hc : Good c)
  (hΔ : (W (Fin.ofNat c.p c.a) (Fin.ofNat c.p c.b)).Δ ≠ 0)
include hc hΔ

/-- A kernel run of `smulJ` ending at `Z ≡ 0` shows `k·P = O` in the specification. -/
theorem smul_eq_inf (x y : ℕ) (hx : x < c.p) (hy : y < c.p)
    (hon : OnCurve (Fin.ofNat c.p c.a) (Fin.ofNat c.p c.b) (.aff (Fin.ofNat c.p x) (Fin.ofNat c.p y)))
    (k : ℕ) (R : Jac) (hR : smulJ c.p c.a k (x, y, 1) = some R) (hz : R.2.2 % c.p = 0) :
    smul (Fin.ofNat c.p c.a) k (.aff (Fin.ofNat c.p x) (Fin.ofNat c.p y)) = .inf := by
  have h2 := hc.pos
  have hns := nonsingular_of_onCurve hΔ hon
  rw [φ_ofNat, φ_ofNat] at hns
  have hrep : RepJ (ℓ := c.p) c.a c.b (x, y, 1) (.some _ _ hns) := ⟨by simp, by simp, by simp⟩
  have hk := smulJ_rep (dvd_refl c.p) (by omega) c.a c.b h2 k _ _ hrep R hR
  have h0 := (rep_zero_iff c.a c.b hk).1 (cast_eq_zero_of_mod (dvd_refl c.p) hz)
  apply ψ_inj hΔ (smul_on hΔ h2 hon k) (show OnCurve _ _ (Point.inf : Point c.p) from trivial)
  rw [ψ_smul hΔ h2 hon, ψ_aff _ _ _ _ _ _ (φ_ofNat x) (φ_ofNat y) hns, ψ_inf]
  exact h0

theorem smul_mod (hord : smul (Fin.ofNat c.p c.a) c.n (Gpt c) = .inf) (m : ℕ) :
    smul (Fin.ofNat c.p c.a) m (Gpt c) = smul (Fin.ofNat c.p c.a) (m % c.n) (Gpt c) := by
  have h2 := hc.pos
  have hG := G_on c hc
  conv_lhs => rw [← Nat.mod_add_div m c.n]
  rw [smul_add' hΔ h2 hG, Nat.mul_comm, smul_mul' hΔ h2 hG, hord, smul_inf, Curve.add_inf]

/-- **ECDSA signing is correct**: every signature the signer returns verifies under SEC 1
§4.1.4 for the public key `d·G`. -/
theorem ecdsaSign_verifies (hord : smul (Fin.ofNat c.p c.a) c.n (Gpt c) = .inf) (d : ℕ)
    (digest : ByteArray) (r s : ℕ) (h : Sign.ecdsaSign c d digest = some (r, s)) :
    VerifyC c (smul (Fin.ofNat c.p c.a) d (Gpt c)) (octets digest) r s := by
  have h2 := hc.pos
  have hn := hc.npos
  have hG := G_on c hc
  rw [Sign.ecdsaSign_eq_ref] at h
  unfold Sign.ecdsaSignRef at h
  cases hk : Sign.rfc6979 c d digest with
  | none => rw [hk, Option.bind_eq_bind, Option.bind_none] at h; cases h
  | some k =>
  rw [hk, Option.bind_eq_bind, Option.bind_some] at h
  obtain ⟨hk1, hkn⟩ := Sign.rfc6979_lt c d digest k hk
  rw [toAffine_rep c hc.fp hc.pos _ _ (smul_rep c hc.fp hc.pos _ _ (G_rep c hc) hG k)] at h
  cases hP : smul (Fin.ofNat c.p c.a) k (Gpt c) with
  | inf => rw [hP, affineOf, Option.bind_eq_bind, Option.bind_none] at h; cases h
  | aff X₁ Y₁ =>
  rw [hP, affineOf, Option.bind_eq_bind, Option.bind_some] at h
  dsimp only at h
  split at h
  · cases h
  rename_i hrs
  simp only [Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hr, hs⟩ := h
  subst hr
  simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hrs
  rw [hs] at hrs
  have hR : 1 ≤ X₁.val % c.n ∧ X₁.val % c.n < c.n ∧ 1 ≤ s ∧ s < c.n :=
    ⟨by omega, Nat.mod_lt _ (by omega), by omega, by rw [← hs]; exact Nat.mod_lt _ (by omega)⟩
  obtain ⟨hwlt, hsw, -⟩ := inv_mod_n c hc s hR.2.2.1 hR.2.2.2
  obtain ⟨-, hkk, -⟩ := inv_mod_n c hc k hk1 hkn
  refine ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2, _, hwlt, hsw, X₁, Y₁, ?_, rfl⟩
  have he : hashInt (Nat.log2 c.n + 1) (octets digest) = Sign.bits2int c digest :=
    (hash_e digest _).symm
  rw [he, ← smul_mul' hΔ h2 hG, ← smul_add' hΔ h2 hG, smul_mod c hc hΔ hord, ← hP]
  congr 1
  generalize Sign.bits2int c digest = e at hs ⊢
  generalize (X₁ : ℕ) % c.n = r at hs ⊢
  generalize s ^ (c.n - 2) % c.n = w at hsw ⊢
  rw [← Nat.mod_eq_of_lt hkn, ← ZMod.natCast_eq_natCast_iff']
  have hs' := congrArg (fun t : ℕ => (t : ZMod c.n)) hs
  have hsw' := congrArg (fun t : ℕ => (t : ZMod c.n)) hsw
  have hkk' := congrArg (fun t : ℕ => (t : ZMod c.n)) hkk
  simp only [RSA.powMod_eq, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.cast_pow] at hs' hsw' hkk' ⊢
  rw [← hs'] at hsw'
  linear_combination (-((w : ZMod c.n) * (e + r * d))) * hkk' + (k : ZMod c.n) * hsw'

end Generic

/-! ## The three curves -/

instance : Fact EC.P256.p.Prime := ⟨isPrime_iff.1 Primes.p256_prime.2⟩
instance : Fact EC.P384.p.Prime := ⟨isPrime_iff.1 Primes.p384_prime.2⟩
instance : Fact EC.P521.p.Prime := ⟨isPrime_iff.1 Primes.p521_prime.2⟩

theorem Δ_P256 : (W (Fin.ofNat EC.P256.p EC.P256.a) (Fin.ofNat EC.P256.p EC.P256.b)).Δ ≠ 0 :=
  Δ_ne _ _ good_P256.pos (by decide +kernel)
theorem Δ_P384 : (W (Fin.ofNat EC.P384.p EC.P384.a) (Fin.ofNat EC.P384.p EC.P384.b)).Δ ≠ 0 :=
  Δ_ne _ _ good_P384.pos (by decide +kernel)
set_option maxRecDepth 20000 in
theorem Δ_P521 : (W (Fin.ofNat EC.P521.p EC.P521.a) (Fin.ofNat EC.P521.p EC.P521.b)).Δ ≠ 0 :=
  Δ_ne _ _ P521.good_P521'.pos (by decide +kernel)

/-- `[n]G` by the kernel-run checker ends at `Z ≡ 0`. -/
def zeroAt (c : EC.Curve) : Bool :=
  match smulJ c.p c.a c.n (c.gx, c.gy, 1) with
  | some R => R.2.2 % c.p == 0
  | none => false

theorem order_of_zeroAt (c : EC.Curve) [NeZero c.p] [Fact c.p.Prime] (hc : Good c)
    (hΔ : (W (Fin.ofNat c.p c.a) (Fin.ofNat c.p c.b)).Δ ≠ 0) (h : zeroAt c = true) :
    smul (Fin.ofNat c.p c.a) c.n (Gpt c) = .inf := by
  unfold zeroAt at h
  split at h
  · rename_i R hR
    exact smul_eq_inf c hc hΔ c.gx c.gy hc.gx hc.gy (G_on c hc) c.n R hR (by simpa using h)
  · cases h

/-- **`n·G = O`** for the P-256 base point. -/
theorem order_P256 : smul (Fin.ofNat EC.P256.p EC.P256.a) EC.P256.n (Gpt EC.P256) = .inf :=
  order_of_zeroAt _ good_P256 Δ_P256 (by decide +kernel)
theorem order_P384 : smul (Fin.ofNat EC.P384.p EC.P384.a) EC.P384.n (Gpt EC.P384) = .inf :=
  order_of_zeroAt _ good_P384 Δ_P384 (by decide +kernel)
set_option maxRecDepth 20000 in
theorem order_P521 : smul (Fin.ofNat EC.P521.p EC.P521.a) EC.P521.n (Gpt EC.P521) = .inf :=
  order_of_zeroAt _ P521.good_P521' Δ_P521 (by decide +kernel)

/-- **ECDSA P-256 signing (`Sign.ecdsaSign EC.P256`)**: every signature verifies under
`CurveSpec.Verify CurveSpec.P256` for the public key `d·G`. -/
theorem ecdsaSign_P256 (d : ℕ) (digest : ByteArray) (r s : ℕ)
    (h : Sign.ecdsaSign EC.P256 d digest = some (r, s)) :
    Verify CurveSpec.P256 (smul CurveSpec.P256.fa d CurveSpec.P256.G) (octets digest) r s := by
  rw [P256_fa]
  exact (verifyC_P256 _ _ _ _).1 (ecdsaSign_verifies _ good_P256 Δ_P256 order_P256 d digest r s h)

theorem ecdsaSign_P384 (d : ℕ) (digest : ByteArray) (r s : ℕ)
    (h : Sign.ecdsaSign EC.P384 d digest = some (r, s)) :
    Verify CurveSpec.P384 (smul CurveSpec.P384.fa d CurveSpec.P384.G) (octets digest) r s := by
  rw [P384_fa]
  exact (verifyC_P384 _ _ _ _).1 (ecdsaSign_verifies _ good_P384 Δ_P384 order_P384 d digest r s h)

set_option maxRecDepth 20000 in
theorem ecdsaSign_P521 (d : ℕ) (digest : ByteArray) (r s : ℕ)
    (h : Sign.ecdsaSign EC.P521 d digest = some (r, s)) :
    Verify CurveSpec.P521 (smul CurveSpec.P521.fa d CurveSpec.P521.G) (octets digest) r s := by
  rw [P521_fa]
  exact (verifyC_P521 _ _ _ _).1
    (ecdsaSign_verifies _ P521.good_P521' Δ_P521 order_P521 d digest r s h)

end LeanTLSMath.ECDSA
