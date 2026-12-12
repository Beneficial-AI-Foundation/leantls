import LeanTLS.CT.Curve
import LeanTLS.EC
/-!
# The fixed-width curve code computes the `Nat` curve code

For a field `F` with `F.Ok` and a curve `c` with `c.p = F.p`, and Jacobian points whose
coordinates stand for `Nat` coordinates below `p` (`PRel`):

* `dblP_sim`, `addP_sim`, `stepP_sim`: `dblP`, `addP`, `stepP` compute `EC.Curve.double`,
  `EC.Curve.add`, `EC.Curve.fixedStep` exactly, every exceptional case included (they are
  selected by masks instead of branches);
* `smulP_sim`: `smulP F c.a c.bits` on the digits of `k` computes `EC.Curve.smulFixed k`, hence
  (`EC.Curve.smulFixed_eq_smul`, `Curve.Props`) the SEC 1 scalar multiple;
* `affP_sim`: `affP` computes `EC.Curve.toAffine` (its mask says when the result is `none`).
-/
namespace LeanTLS.CT
open Leak

theorem maskOf_or (a b : Bool) : maskOf a ||| maskOf b = maskOf (a || b) := by
  cases a <;> cases b <;> decide

theorem maskOf_beq (a b : Nat) : maskOf (decide (a = b)) = maskOf (a == b) := by
  cases h : a == b <;> simp_all

/-- The digits of a point stand for a `Nat` Jacobian triple (reduced coordinates). -/
structure PRel (F : Field) (P : JP UInt32) (q : EC.Curve.Jac) : Prop where
  wx : F.WF P.1
  wy : F.WF P.2.1
  wz : F.WF P.2.2
  vx : F.φ P.1 = q.1
  vy : F.φ P.2.1 = q.2.1
  vz : F.φ P.2.2 = q.2.2

theorem EC_mul'_mod_left (c : EC.Curve) (k x : Nat) : c.mul' (k % c.p) x = c.mul' k x := by
  simp only [EC.Curve.mul', Nat.mod_mul_mod]

section Sim
variable {m : Type → Type} [Monad m] [Tick m] [Run m] (F : Field) (hF : F.Ok)

theorem c_wf_mul {A C : List UInt32} (hF : F.Ok) (hA : F.WF A) (hC : F.WF C) :
    F.WF (Run.run (fmul F A C : m _)) := (fmul_spec F hF A C hA hC).1
theorem c_wf_add {A C : List UInt32} (hF : F.Ok) (hA : F.WF A) (hC : F.WF C) :
    F.WF (Run.run (fadd F A C : m _)) := (fadd_spec F hF A C hA hC).1
theorem c_wf_sub {A C : List UInt32} (hF : F.Ok) (hA : F.WF A) (hC : F.WF C) :
    F.WF (Run.run (fsub F A C : m _)) := (fsub_spec F hF A C hA hC).1
theorem c_wf_const (hF : F.Ok) (x : Nat) : F.WF (fconst F x : List UInt32) := (fconst_spec F hF x).1

variable (c : EC.Curve) (hp : c.p = F.p)

theorem c_φ_mul {A C : List UInt32} (hF : F.Ok) (hp : c.p = F.p) (hA : F.WF A) (hC : F.WF C) :
    F.φ (Run.run (fmul F A C : m _)) = c.mul' (F.φ A) (F.φ C) := by
  rw [(fmul_spec F hF A C hA hC).2, EC.Curve.mul', hp]
theorem c_φ_add {A C : List UInt32} (hF : F.Ok) (hp : c.p = F.p) (hA : F.WF A) (hC : F.WF C) :
    F.φ (Run.run (fadd F A C : m _)) = c.add' (F.φ A) (F.φ C) := by
  rw [(fadd_spec F hF A C hA hC).2, EC.Curve.add', hp]
theorem c_φ_sub {A C : List UInt32} (hF : F.Ok) (hp : c.p = F.p) (hA : F.WF A) (hC : F.WF C) :
    F.φ (Run.run (fsub F A C : m _)) = c.sub' (F.φ A) (F.φ C) := by
  rw [(fsub_spec F hF A C hA hC).2, EC.Curve.sub', hp]
theorem c_φ_const (hF : F.Ok) (hp : c.p = F.p) (x : Nat) :
    F.φ (fconst F x : List UInt32) = x % c.p := by
  rw [(fconst_spec F hF x).2, hp]

theorem selP_rel (k : UInt32) (b : Bool) (hk : k = maskOf b) (P Q : JP UInt32) (p q : EC.Curve.Jac)
    (hP : PRel F P p) (hQ : PRel F Q q) :
    PRel F (Run.run (selP k P Q : m _)) (if b then p else q) := by
  subst hk
  have l1 : P.1.length = Q.1.length := by rw [hP.wx.1, hQ.wx.1]
  have l2 : P.2.1.length = Q.2.1.length := by rw [hP.wy.1, hQ.wy.1]
  have l3 : P.2.2.length = Q.2.2.length := by rw [hP.wz.1, hQ.wz.1]
  simp only [selP, Run.run_bind, Run.run_pure, selRow_spec b _ _ l1, selRow_spec b _ _ l2,
    selRow_spec b _ _ l3]
  cases b
  · exact hQ
  · exact hP

include hF hp in
theorem infP_rel : PRel F (infP F) EC.Curve.infinity := by
  have h1 : 1 < c.p := by have := hF.big; omega
  refine ⟨c_wf_const F hF 1, c_wf_const F hF 1, c_wf_const F hF 0, ?_, ?_, ?_⟩ <;>
    simp only [infP, EC.Curve.infinity, c_φ_const F c hF hp, Nat.mod_eq_of_lt h1, Nat.zero_mod]

/-- Discharger: well-formedness of a chain of field operations. -/
macro "wf_chain" : tactic =>
  `(tactic| repeat first | assumption | apply c_wf_mul | apply c_wf_add | apply c_wf_sub |
      apply c_wf_const)

include hF hp in
theorem dblP_sim (P : JP UInt32) (q : EC.Curve.Jac) (h : PRel F P q) :
    PRel F (Run.run (dblP F c.a P : m _)) (c.double q) := by
  obtain ⟨X, Y, Z⟩ := P
  obtain ⟨x, y, z⟩ := q
  obtain ⟨hX, hY, hZ, h1, h2, h3⟩ := h
  simp only at hX hY hZ h1 h2 h3
  subst h1 h2 h3
  simp only [dblP, Run.run_bind, run_or]
  unfold EC.Curve.double
  apply selP_rel F _ (F.φ Z == 0 || F.φ Y == 0)
  · rw [fzero_spec F hF _ hZ, fzero_spec F hF _ hY, maskOf_beq, maskOf_beq, maskOf_or]
  · exact infP_rel F hF c hp
  · refine ⟨by wf_chain, by wf_chain, by wf_chain, ?_, ?_, ?_⟩ <;>
      simp (disch := wf_chain) only [c_φ_mul F c hF hp, c_φ_add F c hF hp, c_φ_sub F c hF hp,
        c_φ_const F c hF hp, EC_mul'_mod_left]

include hF hp in
theorem addP_sim (P Q : JP UInt32) (p q : EC.Curve.Jac) (hP : PRel F P p) (hQ : PRel F Q q) :
    PRel F (Run.run (addP F c.a P Q : m _)) (c.add p q) := by
  have hD := dblP_sim (m := m) F hF c hp P p hP
  obtain ⟨X1, Y1, Z1⟩ := P
  obtain ⟨X2, Y2, Z2⟩ := Q
  obtain ⟨x1, y1, z1⟩ := p
  obtain ⟨x2, y2, z2⟩ := q
  have hP' := hP
  have hQ' := hQ
  obtain ⟨hX1, hY1, hZ1, e1, e2, e3⟩ := hP
  obtain ⟨hX2, hY2, hZ2, e4, e5, e6⟩ := hQ
  simp only at hX1 hY1 hZ1 e1 e2 e3 hX2 hY2 hZ2 e4 e5 e6
  subst e1 e2 e3 e4 e5 e6
  simp only [addP, Run.run_bind, EC.Curve.add]
  apply selP_rel F _ (F.φ Z1 == 0)
  · rw [fzero_spec F hF _ hZ1, maskOf_beq]
  · exact hQ'
  apply selP_rel F _ (F.φ Z2 == 0)
  · rw [fzero_spec F hF _ hZ2, maskOf_beq]
  · exact hP'
  apply selP_rel F _ (c.mul' (F.φ X1) (c.mul' (F.φ Z2) (F.φ Z2)) ==
    c.mul' (F.φ X2) (c.mul' (F.φ Z1) (F.φ Z1)))
  · rw [feq_spec F hF _ _ (by wf_chain) (by wf_chain)]
    simp (disch := wf_chain) only [c_φ_mul F c hF hp, maskOf_beq]
  · apply selP_rel F _ (c.mul' (F.φ Y1) (c.mul' (F.φ Z2) (c.mul' (F.φ Z2) (F.φ Z2))) ==
      c.mul' (F.φ Y2) (c.mul' (F.φ Z1) (c.mul' (F.φ Z1) (F.φ Z1))))
    · rw [feq_spec F hF _ _ (by wf_chain) (by wf_chain)]
      simp (disch := wf_chain) only [c_φ_mul F c hF hp, maskOf_beq]
    · exact hD
    · exact infP_rel F hF c hp
  · refine ⟨by wf_chain, by wf_chain, by wf_chain, ?_, ?_, ?_⟩ <;>
      simp (disch := wf_chain) only [c_φ_mul F c hF hp, c_φ_add F c hF hp, c_φ_sub F c hF hp,
        c_φ_const F c hF hp, EC_mul'_mod_left]

include hF hp in
theorem stepP_sim (pt acc : JP UInt32) (p a0 : EC.Curve.Jac) (hpt : PRel F pt p)
    (hacc : PRel F acc a0) (bit : Bool) :
    PRel F (Run.run (stepP F c.a pt acc (maskOf bit) : m _)) (c.fixedStep p a0 bit) := by
  have hinf : Run.run (fzero acc.2.2 : m _) = maskOf (a0.2.2 == 0) := by
    rw [fzero_spec F hF _ hacc.wz, hacc.vz, maskOf_beq]
  simp only [stepP, Run.run_bind, hinf]
  unfold EC.Curve.fixedStep
  simp only [EC.Curve.sel_eq]
  have hx := selP_rel (m := m) F _ (a0.2.2 == 0) rfl pt acc p a0 hpt hacc
  have hdx := dblP_sim (m := m) F hF c hp _ _ hx
  have hsx := addP_sim (m := m) F hF c hp _ _ _ _ hdx hpt
  exact selP_rel F _ _ rfl _ _ _ _ (selP_rel F _ bit rfl _ _ _ _ hpt (infP_rel F hF c hp))
    (selP_rel F _ bit rfl _ _ _ _ hsx hdx)

theorem val_testBit : ∀ (l : List UInt32) (t : Nat),
    (val l).testBit t = (l.getD (t / 32) 0).toNat.testBit (t % 32)
  | [], t => by simp
  | x :: xs, t => by
    have hx : x.toNat < 2 ^ 32 := x.toNat_lt
    simp only [val]
    by_cases ht : t < 32
    · rw [Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, List.getD_cons_zero]
      have h1 : (x.toNat + 4294967296 * val xs) % 2 ^ 32 = x.toNat := by
        rw [show (4294967296 : Nat) = 2 ^ 32 from rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      rw [← h1, Nat.testBit_mod_two_pow]; simp [ht]
    · have e1 : t = (t - 32) + 32 := by omega
      have e2 : t / 32 = (t - 32) / 32 + 1 := by omega
      have e3 : t % 32 = (t - 32) % 32 := by omega
      rw [e2, e3, List.getD_cons_succ, ← val_testBit xs (t - 32)]
      conv => lhs; rw [e1]
      rw [← Nat.testBit_div_two_pow, show (4294967296 : Nat) = 2 ^ 32 from rfl,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem digitBit_spec (kd : List UInt32) (t : Nat) :
    Run.run (digitBit kd t : m _) = maskOf ((val kd).testBit t) := by
  simp only [digitBit, run_bit, lit_u32]
  rw [bitW_eq _ _ (Nat.mod_lt _ (by decide)), val_testBit]

include hF hp in
theorem smulLoop_sim (kd : List UInt32) (pt : JP UInt32) (p : EC.Curve.Jac) (hpt : PRel F pt p) :
    ∀ (l : List Nat) (acc : JP UInt32) (a0 : EC.Curve.Jac), PRel F acc a0 →
    PRel F (Run.run (smulLoop F c.a kd pt l acc : m _))
      (l.foldl (fun acc t => c.fixedStep p acc ((val kd).testBit t)) a0)
  | [], acc, a0, h => by simpa [smulLoop] using h
  | t :: l, acc, a0, h => by
    simp only [smulLoop, Run.run_bind, List.foldl_cons, digitBit_spec]
    exact smulLoop_sim kd pt p hpt l _ _ (stepP_sim F hF c hp pt acc p a0 hpt h _)

/-- **Scalar multiplication**: on the digits of `k`, `smulP` with `c.bits` iterations computes
`EC.Curve.smulFixed k` (equal to `smul`, the SEC 1 multiple, for `k < 2 ^ c.bits`). -/
theorem smulP_sim (hF : F.Ok) (hp : c.p = F.p) (kd : List UInt32) (pt : JP UInt32) (p : EC.Curve.Jac)
    (hpt : PRel F pt p) :
    PRel F (Run.run (smulP F c.a c.bits kd pt : m _)) (c.smulFixed (val kd) p) := by
  rw [EC.Curve.smulFixed_def]
  exact smulLoop_sim F hF c hp kd pt p hpt _ _ _ (infP_rel F hF c hp)

include hF hp in
/-- **To affine**: the mask is "`Z = 0`" and the digits are those of `EC.Curve.toAffine`. -/
theorem affP_sim (P : JP UInt32) (q : EC.Curve.Jac) (h : PRel F P q) :
    (Run.run (affP F P : m _)).1 = maskOf (q.2.2 == 0) ∧
    (Run.run (affP F P : m _)).2.1.length = F.n ∧ (Run.run (affP F P : m _)).2.2.length = F.n ∧
    c.toAffine q = (if q.2.2 == 0 then none else
      some (val (Run.run (affP F P : m _)).2.1, val (Run.run (affP F P : m _)).2.2)) := by
  obtain ⟨X, Y, Z⟩ := P
  obtain ⟨x, y, z⟩ := q
  obtain ⟨hX, hY, hZ, e1, e2, e3⟩ := h
  simp only at hX hY hZ e1 e2 e3
  subst e1 e2 e3
  have hz : F.φ Z < c.p := hp ▸ Field.φ_lt F hF Z
  obtain ⟨hzw, hzv⟩ := fpow_spec (m := m) F hF Z hZ (F.p - 2)
  simp only [affP, Run.run_bind, Run.run_pure]
  generalize Run.run (fpow F Z (F.p - 2) : m _) = zi at hzw hzv
  refine ⟨by rw [fzero_spec F hF _ hZ, maskOf_beq], (toPlain_spec F hF _ (by wf_chain)).1,
    (toPlain_spec F hF _ (by wf_chain)).1, ?_⟩
  rw [(toPlain_spec F hF _ (by wf_chain)).2, (toPlain_spec F hF _ (by wf_chain)).2]
  simp (disch := wf_chain) only [c_φ_mul F c hF hp]
  have hz' : F.φ Z % F.p = F.φ Z := Nat.mod_eq_of_lt (hp ▸ hz)
  simp only [EC.Curve.toAffine, EC.Curve.inv, RSA.powMod_eq, hzv, hp, hz']

end Sim

end LeanTLS.CT
