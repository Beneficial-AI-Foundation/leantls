import LeanTLS.X25519
/-!
# The fixed-width X25519 is the `Nat` X25519, and its events do not depend on the inputs

* `X25519.x25519_eq_nat`: for every scalar and u-coordinate, `X25519.x25519` (fixed-width
  digits, what the binaries run) returns exactly `X25519.x25519Nat` (RFC 7748 §5 over `Nat`),
  so every theorem about the `Nat` ladder (`Spec.KeysProps.ladderXZ_eq_ref`, the RFC vectors)
  is about the code that runs.
* `x25519M_evs`: run in `Leak.Rec`, the code reports the same events for every scalar and every
  u-coordinate (`x25519M_trace_eq`), and every operation on a secret word is one of these events
  (`LeanTLS.CT.Machine`). The 255 steps include the leading bits: no early exit.
-/
namespace LeanTLS.CT
open Leak

theorem F25519_ok : F25519.Ok := Field.okB_ok _ (by decide +kernel)


section Sim
variable {m : Type → Type} [Monad m] [Tick m] [Run m]

theorem x_wf_fadd {A C : List UInt32} (hA : F25519.WF A) (hC : F25519.WF C) :
    F25519.WF (Run.run (fadd F25519 A C : m _)) := (fadd_spec F25519 F25519_ok A C hA hC).1
theorem x_wf_fsub {A C : List UInt32} (hA : F25519.WF A) (hC : F25519.WF C) :
    F25519.WF (Run.run (fsub F25519 A C : m _)) := (fsub_spec F25519 F25519_ok A C hA hC).1
theorem x_wf_fmul {A C : List UInt32} (hA : F25519.WF A) (hC : F25519.WF C) :
    F25519.WF (Run.run (fmul F25519 A C : m _)) := (fmul_spec F25519 F25519_ok A C hA hC).1
theorem x_φ_fadd {A C : List UInt32} (hA : F25519.WF A) (hC : F25519.WF C) :
    F25519.φ (Run.run (fadd F25519 A C : m _)) = X25519.fadd (F25519.φ A) (F25519.φ C) :=
  (fadd_spec F25519 F25519_ok A C hA hC).2
theorem x_φ_fsub {A C : List UInt32} (hA : F25519.WF A) (hC : F25519.WF C) :
    F25519.φ (Run.run (fsub F25519 A C : m _)) = X25519.fsub (F25519.φ A) (F25519.φ C) :=
  (fsub_spec F25519 F25519_ok A C hA hC).2
theorem x_φ_fmul {A C : List UInt32} (hA : F25519.WF A) (hC : F25519.WF C) :
    F25519.φ (Run.run (fmul F25519 A C : m _)) = X25519.fmul (F25519.φ A) (F25519.φ C) :=
  (fmul_spec F25519 F25519_ok A C hA hC).2
theorem x_wf_const (x : Nat) : F25519.WF (fconst F25519 x : List UInt32) := (fconst_spec F25519 F25519_ok x).1
theorem x_φ_a24 : F25519.φ (fconst F25519 121665 : List UInt32) = X25519.a24 := by
  rw [(fconst_spec F25519 F25519_ok 121665).2]; decide +kernel

theorem maskOf_xor (a b : Bool) : maskOf a ^^^ maskOf b = maskOf (a ^^ b) := by
  cases a <;> cases b <;> decide

theorem cswapRow_spec (b : Bool) (a c : List UInt32) (h : a.length = c.length) :
    Run.run (cswapRow (maskOf b) a c : m _) = if b then (c, a) else (a, c) := by
  simp only [cswapRow, Run.run_bind, Run.run_pure, selRow_spec b c a h.symm, selRow_spec b a c h]
  cases b <;> rfl

/-- The fixed-width state stands for the `Nat` ladder state. -/
structure LRel (st : LSt UInt32) (s : X25519.LadderState) : Prop where
  x2 : F25519.WF st.x2
  z2 : F25519.WF st.z2
  x3 : F25519.WF st.x3
  z3 : F25519.WF st.z3
  vx2 : F25519.φ st.x2 = s.1
  vz2 : F25519.φ st.z2 = s.2.1
  vx3 : F25519.φ st.x3 = s.2.2.1
  vz3 : F25519.φ st.z3 = s.2.2.2.1
  sw : st.sw = maskOf s.2.2.2.2

/-- **One step**: the fixed-width step on a state standing for `s` stands for `ladderStep u s b`. -/
theorem lstep_rel (x1 : List UInt32) (hx1 : F25519.WF x1) (st : LSt UInt32) (s : X25519.LadderState)
    (h : LRel st s) (b : Bool) :
    LRel (Run.run (lstep x1 st (maskOf b) : m _)) (X25519.ladderStep (F25519.φ x1) s b) := by
  obtain ⟨X2, Z2, X3, Z3, SW⟩ := st
  obtain ⟨x2, z2, x3, z3, sw⟩ := s
  obtain ⟨h1, h2, h3, h4, rfl, rfl, rfl, rfl, h9⟩ := h
  simp only at h9; subst h9
  have l1 : X2.length = X3.length := by rw [h1.1, h3.1]
  have l2 : Z2.length = Z3.length := by rw [h2.1, h4.1]
  simp only [lstep, Run.run_bind, Run.run_pure, run_xor, maskOf_xor, cswapRow_spec _ _ _ l1,
    cswapRow_spec _ _ _ l2, X25519.ladderStep, X25519.cswap_eq]
  cases (sw ^^ b) <;>
    simp only [Bool.false_eq_true, ↓reduceIte] <;>
    exact ⟨by repeat first | assumption | apply x_wf_fadd | apply x_wf_fsub | apply x_wf_fmul | apply x_wf_const,
      by repeat first | assumption | apply x_wf_fadd | apply x_wf_fsub | apply x_wf_fmul | apply x_wf_const,
      by repeat first | assumption | apply x_wf_fadd | apply x_wf_fsub | apply x_wf_fmul | apply x_wf_const,
      by repeat first | assumption | apply x_wf_fadd | apply x_wf_fsub | apply x_wf_fmul | apply x_wf_const,
      by simp (disch := repeat first | assumption | apply x_wf_fadd | apply x_wf_fsub | apply x_wf_fmul | apply x_wf_const) only [x_φ_fadd, x_φ_fsub, x_φ_fmul, x_φ_a24],
      by simp (disch := repeat first | assumption | apply x_wf_fadd | apply x_wf_fsub | apply x_wf_fmul | apply x_wf_const) only [x_φ_fadd, x_φ_fsub, x_φ_fmul, x_φ_a24],
      by simp (disch := repeat first | assumption | apply x_wf_fadd | apply x_wf_fsub | apply x_wf_fmul | apply x_wf_const) only [x_φ_fadd, x_φ_fsub, x_φ_fmul, x_φ_a24],
      by simp (disch := repeat first | assumption | apply x_wf_fadd | apply x_wf_fsub | apply x_wf_fmul | apply x_wf_const) only [x_φ_fadd, x_φ_fsub, x_φ_fmul, x_φ_a24],
      rfl⟩

end Sim

/-! ## Scalar bits -/

theorem foldr_testBit : ∀ (l : List UInt8) (i j : Nat), j < 8 →
    (l.foldr (fun (x : UInt8) (acc : Nat) => x.toNat + 256 * acc) 0).testBit (8 * i + j) = (l.getD i 0).toNat.testBit j
  | [], i, j, _ => by simp
  | x :: xs, i, j, hj => by
    have hx : x.toNat < 256 := x.toNat_lt
    simp only [List.foldr_cons]
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.getD_cons_zero]
      have h1 : (x.toNat + 256 * List.foldr (fun (x : UInt8) (acc : Nat) => x.toNat + 256 * acc) 0 xs) % 2 ^ 8 = x.toNat := by
        rw [show (2 : Nat) ^ 8 = 256 from rfl, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
      rw [← h1, Nat.testBit_mod_two_pow]; simp [hj]
    | succ i =>
      simp only [List.getD_cons_succ]
      rw [← foldr_testBit xs i j hj]
      have : 8 * (i + 1) + j = (8 * i + j) + 8 := by omega
      rw [this, ← Nat.testBit_div_two_pow]
      congr 1
      rw [show (2 : Nat) ^ 8 = 256 from rfl, Nat.add_mul_div_left _ _ (by decide),
        Nat.div_eq_of_lt hx, Nat.zero_add]

theorem decodeLE_testBit (k : ByteArray) (t : Nat) (ht : t < 256) :
    (decodeLE (k.extract 0 32)).testBit t = (byteAt k (t / 8)).toNat.testBit (t % 8) := by
  have e : t = 8 * (t / 8) + t % 8 := by omega
  conv => lhs; rw [e]
  unfold decodeLE
  rw [← Array.foldr_toList, foldr_testBit _ _ _ (Nat.mod_lt _ (by decide)), ByteArray.data_extract,
    Array.toList_extract, byteAt_eq_getD, List.getD_eq_getElem?_getD, Array.getD_eq_getD_getElem?]
  congr 2
  simp only [List.extract, Nat.sub_zero, List.drop_zero, List.getElem?_take]
  rw [if_pos (by omega)]
  simp

theorem clamp_testBit (n t : Nat) (ht : t < 255) :
    (X25519.clamp n).testBit t = if t = 254 then true else if t < 3 then false else n.testBit t := by
  unfold X25519.clamp
  have hx : (n % 2 ^ 254) / 8 * 8 < 2 ^ 254 := by
    have := Nat.mod_lt n (show 2 ^ 254 > 0 by decide); omega
  split
  · subst_vars
    rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hx]; rfl
  · rw [Nat.testBit_two_pow_add_gt (by omega), show (8 : Nat) = 2 ^ 3 from rfl,
      Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow, Nat.testBit_mod_two_pow]
    split
    · simp; omega
    · simp only [show 3 ≤ t by omega, decide_true, Bool.true_and, show t - 3 + 3 = t by omega,
        show t < 254 by omega]

theorem bytesW_getD (k : ByteArray) (i : Nat) (hi : i < 32) :
    (bytesW k 32).getD i 0 = (byteAt k i).toUInt32 := by
  simp [bytesW, List.getD_eq_getElem?_getD, hi]

theorem scalarBit_spec {m : Type → Type} [Monad m] [Tick m] [Run m] (k : ByteArray) (t : Nat)
    (ht : t < 255) :
    Run.run (scalarBit (bytesW k 32) t : m _) = maskOf ((X25519.decodeScalar k).testBit t) := by
  unfold scalarBit X25519.decodeScalar
  rw [clamp_testBit _ _ ht]
  by_cases h1 : t = 254
  · simp [h1, maskOf]
  · by_cases h2 : t < 3
    · simp [h1, h2, maskOf]
    · simp only [h1, h2, ↓reduceIte, show ¬ 254 < t by omega, false_or, lit_u32]
      rw [run_bit, bytesW_getD _ _ (by omega), bitW_eq _ _ (by omega), UInt8.toNat_toUInt32,
        decodeLE_testBit _ _ (by omega)]

/-! ## The whole ladder -/

section Ladder
variable {m : Type → Type} [Monad m] [Tick m] [Run m]

theorem ladderLoop_rel (k : ByteArray) (x1 : List UInt32) (hx1 : F25519.WF x1) :
    ∀ (l : List Nat), (∀ t ∈ l, t < 255) → ∀ (st : LSt UInt32) (s : X25519.LadderState), LRel st s →
    LRel (Run.run (ladderLoop (bytesW k 32) x1 l st : m _))
      (l.foldl (fun s t => X25519.ladderStep (F25519.φ x1) s ((X25519.decodeScalar k).testBit t)) s)
  | [], _, st, s, h => by simpa [ladderLoop] using h
  | t :: l, hl, st, s, h => by
    simp only [ladderLoop, Run.run_bind, List.foldl_cons]
    rw [scalarBit_spec k t (hl t (List.mem_cons_self ..))]
    exact ladderLoop_rel k x1 hx1 l (fun t' h' => hl t' (List.mem_cons_of_mem _ h')) _ _
      (lstep_rel x1 hx1 st s h _)

theorem ladderM_rel (k : ByteArray) (x1 : List UInt32) (hx1 : F25519.WF x1) :
    F25519.WF (Run.run (ladderM (bytesW k 32) x1 : m _)).1 ∧ F25519.WF (Run.run (ladderM (bytesW k 32) x1 : m _)).2 ∧
    F25519.φ (Run.run (ladderM (bytesW k 32) x1 : m _)).1 = (X25519.ladderXZ (X25519.decodeScalar k) (F25519.φ x1)).1 ∧
    F25519.φ (Run.run (ladderM (bytesW k 32) x1 : m _)).2 = (X25519.ladderXZ (X25519.decodeScalar k) (F25519.φ x1)).2 := by
  have h0 : LRel ⟨fconst F25519 1, fconst F25519 0, x1, fconst F25519 1, 0⟩ (1, 0, F25519.φ x1, 1, false) :=
    ⟨x_wf_const 1, x_wf_const 0, hx1, x_wf_const 1,
      by rw [(fconst_spec F25519 F25519_ok 1).2]; exact Nat.mod_eq_of_lt (by decide +kernel),
      by rw [(fconst_spec F25519 F25519_ok 0).2]; exact Nat.zero_mod _, rfl,
      by rw [(fconst_spec F25519 F25519_ok 1).2]; exact Nat.mod_eq_of_lt (by decide +kernel), rfl⟩
  have hl := ladderLoop_rel (m := m) k x1 hx1 (List.range 255).reverse
    (fun t ht => by simpa using ht) _ _ h0
  rw [X25519.ladderXZ_def]
  simp only [ladderM, Run.run_bind, Run.run_pure, lit_u32]
  generalize Run.run (ladderLoop (bytesW k 32) x1 (List.range 255).reverse _ : m _) = st at hl
  generalize List.foldl _ _ _ = s at hl
  obtain ⟨X2, Z2, X3, Z3, SW⟩ := st
  obtain ⟨x2, z2, x3, z3, sw⟩ := s
  obtain ⟨h1, h2, h3, h4, rfl, rfl, rfl, rfl, h9⟩ := hl
  simp only at h9; subst h9
  rw [cswapRow_spec _ _ _ (by rw [h1.1, h3.1]), cswapRow_spec _ _ _ (by rw [h2.1, h4.1])]
  simp only [X25519.ladderFinish, X25519.cswap_eq]
  cases sw <;> simp [*]

/-- `powMod` with 256 bits is modular exponentiation for exponents below `2^256`. -/
theorem x_powMod_eq (b e m : Nat) (he : e < 2 ^ 256) : X25519.powMod b e m = b ^ e % m := by
  have fold : ∀ j : Nat, (List.range j).reverse.foldl (fun r t =>
      let r := r * r % m
      if e.testBit t then r * b % m else r) (b ^ (e / 2 ^ j) % m) = b ^ e % m := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.reverse_append]
      simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
        List.foldl_cons]
      rw [RSA.powMod_step]
      exact ih
  unfold X25519.powMod
  have := fold 256
  rw [Nat.div_eq_of_lt he, Nat.pow_zero] at this
  exact this

theorem x25519M_eq (k u : ByteArray) :
    wordsBytes (Run.run (x25519M (bytesW k 32) (digitsOf 8 (X25519.decodeU u)) : m _)) =
      X25519.x25519Nat k u := by
  have hp : X25519.p = F25519.p := rfl
  have hU : X25519.decodeU u < F25519.p := Nat.mod_lt _ (by decide)
  have hUw : F25519.WF (digitsOf 8 (X25519.decodeU u)) :=
    ⟨digitsOf_len _ _, by rw [val_digitsOf, Nat.mod_eq_of_lt (Nat.lt_trans hU (by decide))]; exact hU⟩
  have hU' : val (digitsOf 8 (X25519.decodeU u)) = X25519.decodeU u := by
    rw [val_digitsOf, Nat.mod_eq_of_lt (Nat.lt_trans hU (by decide))]
  obtain ⟨hx1, hφ1⟩ := ofPlain_spec (m := m) F25519 F25519_ok _ hUw
  rw [hU'] at hφ1
  simp only [x25519M, Run.run_bind]
  generalize Run.run (ofPlain F25519 (digitsOf 8 (X25519.decodeU u)) : m _) = x1 at hx1 hφ1
  obtain ⟨hw1, hw2, hv1, hv2⟩ := ladderM_rel (m := m) k x1 hx1
  rw [hφ1] at hv1 hv2
  generalize Run.run (ladderM (bytesW k 32) x1 : m _) = xz at hw1 hw2 hv1 hv2
  obtain ⟨hzw, hzv⟩ := fpow_spec (m := m) F25519 F25519_ok _ hw2 (F25519.p - 2)
  generalize Run.run (fpow F25519 xz.2 (F25519.p - 2) : m _) = zi at hzw hzv
  obtain ⟨hrw, hrv⟩ := fmul_spec (m := m) F25519 F25519_ok _ _ hw1 hzw
  generalize Run.run (fmul F25519 xz.1 zi : m _) = r at hrw hrv
  obtain ⟨hpl, hpv⟩ := toPlain_spec (m := m) F25519 F25519_ok r hrw
  generalize Run.run (toPlain F25519 r : m _) = r' at hpl hpv
  obtain ⟨hb1, hb2, hb3⟩ := unpackLE_spec (m := m) r'
  generalize Run.run (unpackLE r' : m _) = bl at hb1 hb2 hb3
  -- the value
  have hx : val r' = X25519.ladder (X25519.decodeScalar k) (X25519.decodeU u) := by
    rw [hpv, hrv, hzv, hv1, hv2]
    unfold X25519.ladder X25519.finv X25519.fmul
    simp only [x_powMod_eq _ (X25519.p - 2) _ (by decide +kernel), ← hp]
  rw [hx] at hb3
  rw [hpl] at hb1
  have hlt : X25519.ladder (X25519.decodeScalar k) (X25519.decodeU u) < X25519.p := X25519.ladder_lt _ _
  unfold X25519.x25519Nat X25519.encodeU
  generalize X25519.ladder (X25519.decodeScalar k) (X25519.decodeU u) = x at hb3 hlt ⊢
  rw [Nat.mod_eq_of_lt hlt]
  -- bytes
  have hdig : ∀ (l : List UInt32) (i : Nat), Bytes l → i < l.length →
      (l.getD i 0).toNat = leVal l / 256 ^ i % 256 := by
    intro l
    induction l with
    | nil => intro i _ h; simp at h
    | cons y ys ih =>
      intro i hb hi
      have hy : y.toNat < 256 := hb y (List.mem_cons_self ..)
      cases i with
      | zero => simp [leVal, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
      | succ i =>
        simp only [List.getD_cons_succ, leVal]
        rw [ih i (fun z hz => hb z (List.mem_cons_of_mem _ hz)) (by simpa using hi),
          Nat.pow_succ, Nat.mul_comm (256 ^ i), ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hy, Nat.zero_add]
  apply ByteArray.ext
  simp only [wordsBytes, leN]
  apply Array.ext
  · simp [hb1]; rfl
  · intro i h1 h2
    simp only [List.getElem_toArray, List.getElem_map, Array.getElem_ofFn]
    have hi : i < bl.length := by simpa using h1
    have := hdig bl i hb2 hi
    rw [hb3] at this
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at this
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, this, Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.mod_mod]

end Ladder

/-! ## Events: the same for every scalar and every u-coordinate -/

section Trace

theorem F25519_n : F25519.n = 8 := rfl

@[simp] theorem xr_mul_len (a b : List UInt32) : (fmul F25519 a b : Rec _).val.length = 8 :=
  fmul_len (m := Rec) F25519 a b
theorem xr_add_len (a b : List UInt32) (h : a.length = 8) : (fadd F25519 a b : Rec _).val.length = 8 :=
  fadd_len (m := Rec) F25519 a b h
@[simp] theorem xr_sub_len (a b : List UInt32) : (fsub F25519 a b : Rec _).val.length = a.length :=
  fsub_len (m := Rec) F25519 a b
@[simp] theorem xr_const_len (x : Nat) : (fconst F25519 x : List UInt32).length = 8 := fconst_len F25519 x
@[simp] theorem xr_sw1_len (k : UInt32) (a b : List UInt32) : (cswapRow k a b : Rec _).val.1.length = b.length :=
  selRow_len (m := Rec) k b a
@[simp] theorem xr_sw2_len (k : UInt32) (a b : List UInt32) : (cswapRow k a b : Rec _).val.2.length = a.length :=
  selRow_len (m := Rec) k a b
@[simp] theorem xr_sw_evs (k : UInt32) (a b : List UInt32) :
    (cswapRow k a b : Rec _).evs = List.replicate b.length (.op "sel") ++ List.replicate a.length (.op "sel") := by
  simp [cswapRow, selRow_evs]

/-- Events of one step on a state of 8-digit registers (all steps report the same). -/
noncomputable def lstepEvs : List Ev :=
  let z : List UInt32 := List.replicate 8 0
  (lstep z ⟨z, z, z, z, 0⟩ 0 : Rec _).evs

theorem lstep_evs (x1 : List UInt32) (st : LSt UInt32) (kt : UInt32) (h1 : x1.length = 8)
    (h2 : st.x2.length = 8) (h3 : st.z2.length = 8) (h4 : st.x3.length = 8) (h5 : st.z3.length = 8) :
    (lstep x1 st kt : Rec _).evs = lstepEvs := by
  have hz : (List.replicate 8 (0 : UInt32)).length = 8 := List.length_replicate
  simp (disch := simp only [xr_sw1_len, xr_sw2_len, xr_mul_len, xr_sub_len, h1, h2, h3, h4, h5, hz,
      xr_const_len]) only [lstepEvs, lstep, Rec.bind_evs, Rec.bind_val,
    Rec.pure_evs, evs_xor, xr_sw_evs, fadd_evs, fsub_evs, fmul_evs, xr_mul_len, xr_sub_len,
    xr_sw1_len, xr_sw2_len, xr_const_len, xr_add_len, h1, h2, h3, h4, h5, hz, F25519_n]

theorem lstep_len (x1 : List UInt32) (st : LSt UInt32) (kt : UInt32) :
    (lstep x1 st kt : Rec _).val.x2.length = 8 ∧ (lstep x1 st kt : Rec _).val.z2.length = 8 ∧
    (lstep x1 st kt : Rec _).val.x3.length = 8 ∧ (lstep x1 st kt : Rec _).val.z3.length = 8 := by
  simp only [lstep, Rec.bind_val, Rec.pure_val, xr_mul_len, and_self]

/-- The scalar-bit reads: one `bit` event at each non-clamped position (a public set). -/
def bitEvs (t : Nat) : List Ev := if t = 254 then [] else if t < 3 ∨ 254 < t then [] else [.op "bit"]

theorem scalarBit_evs (kb : List UInt32) (t : Nat) : (scalarBit kb t : Rec _).evs = bitEvs t := by
  unfold scalarBit bitEvs
  split
  · rfl
  · split <;> rfl

theorem ladderLoop_evs (kb x1 : List UInt32) (h1 : x1.length = 8) : ∀ (l : List Nat) (st : LSt UInt32),
    st.x2.length = 8 → st.z2.length = 8 → st.x3.length = 8 → st.z3.length = 8 →
    (ladderLoop kb x1 l st : Rec _).evs = (l.map fun t => bitEvs t ++ lstepEvs).flatten ∧
    (ladderLoop kb x1 l st : Rec _).val.x2.length = 8 ∧ (ladderLoop kb x1 l st : Rec _).val.z2.length = 8 ∧
    (ladderLoop kb x1 l st : Rec _).val.x3.length = 8 ∧ (ladderLoop kb x1 l st : Rec _).val.z3.length = 8
  | [], st, h2, h3, h4, h5 => ⟨rfl, h2, h3, h4, h5⟩
  | t :: l, st, h2, h3, h4, h5 => by
    obtain ⟨l2, l3, l4, l5⟩ := lstep_len x1 st (scalarBit kb t : Rec _).val
    obtain ⟨ih1, ih2⟩ := ladderLoop_evs kb x1 h1 l _ l2 l3 l4 l5
    simp only [ladderLoop, Rec.bind_evs, Rec.bind_val, scalarBit_evs,
      lstep_evs x1 st _ h1 h2 h3 h4 h5, ih1, List.map_cons, List.flatten_cons, List.append_assoc]
    exact ⟨trivial, ih2⟩

/-- The events of X25519: a fixed list (that of an all-zero input). -/
noncomputable def x25519Evs : List Ev :=
  (x25519M (List.replicate 32 (0 : UInt32)) (List.replicate 8 (0 : UInt32)) : Rec _).evs

def swapEvs : List Ev := List.replicate 8 (.op "sel") ++ List.replicate 8 (.op "sel")

/-- The end of the ladder after any loop `L` (a variable, so that the kernel compares the events
without running the 255 steps). -/
theorem ladderEnd_evs (L : Rec (LSt UInt32)) (l2 : L.val.x2.length = 8) (l3 : L.val.z2.length = 8)
    (l4 : L.val.x3.length = 8) (l5 : L.val.z3.length = 8) :
    let r : Rec (List UInt32 × List UInt32) := do
      let st ← L
      let p1 ← cswapRow st.sw st.x2 st.x3
      let p2 ← cswapRow st.sw st.z2 st.z3
      pure (p1.1, p2.1)
    r.evs = L.evs ++ (swapEvs ++ swapEvs) ∧ r.val.1.length = 8 ∧ r.val.2.length = 8 := by
  simp only [Rec.bind_evs', Rec.bind_val', Rec.pure_evs', Rec.pure_val', xr_sw_evs, xr_sw1_len,
    l2, l3, l4, l5, List.append_nil, swapEvs, and_self]

theorem ladderM_evs (kb x1 : List UInt32) (h1 : x1.length = 8) :
    (ladderM kb x1 : Rec _).evs =
      ((List.range 255).reverse.map fun t => bitEvs t ++ lstepEvs).flatten ++ (swapEvs ++ swapEvs) ∧
    (ladderM kb x1 : Rec _).val.1.length = 8 ∧ (ladderM kb x1 : Rec _).val.2.length = 8 := by
  obtain ⟨e1, l2, l3, l4, l5⟩ := ladderLoop_evs kb x1 h1 (List.range 255).reverse
    ⟨fconst F25519 1, fconst F25519 0, x1, fconst F25519 1, Word.lit 0⟩
    (xr_const_len 1) (xr_const_len 0) h1 (xr_const_len 1)
  have h := ladderEnd_evs _ l2 l3 l4 l5
  rw [e1] at h
  exact h

/-- The events of X25519 in closed form. -/
noncomputable def x25519EvsF : List Ev :=
  montMulEvs 8 8 ++ ((((List.range 255).reverse.map fun t => bitEvs t ++ lstepEvs).flatten ++
    (swapEvs ++ swapEvs)) ++
    (((expBits (F25519.p - 2)).map fun b => montMulEvs 8 8 ++ if b then montMulEvs 8 8 else []).flatten ++
    (montMulEvs 8 8 ++ (montMulEvs 8 8 ++ List.replicate 32 (.op "byte")))))

/-- `x25519M` around any ladder `LM` that reports the events `E`, with any public exponent `e`
(variables, so that the kernel compares the events without computing them). -/
theorem x25519End_evs (LM : List UInt32 → Rec (List UInt32 × List UInt32)) (E : List Ev) (e : Nat)
    (hLM : ∀ x1, x1.length = 8 → (LM x1).evs = E ∧ (LM x1).val.1.length = 8 ∧ (LM x1).val.2.length = 8)
    (ud : List UInt32) (hu : ud.length = 8) :
    (do let x1 ← ofPlain F25519 ud
        let xz ← LM x1
        let zi ← fpow F25519 xz.2 e
        let r ← fmul F25519 xz.1 zi
        let r ← toPlain F25519 r
        unpackLE r : Rec (List UInt32)).evs =
      montMulEvs 8 8 ++ (E ++
        (((expBits e).map fun b => montMulEvs 8 8 ++ if b then montMulEvs 8 8 else []).flatten ++
        (montMulEvs 8 8 ++ (montMulEvs 8 8 ++ List.replicate 32 (.op "byte"))))) := by
  unfold ofPlain toPlain
  obtain ⟨e1, l1, l2⟩ := hLM (fmul F25519 ud (litRow F25519.r2) : Rec _).val (xr_mul_len _ _)
  simp only [Rec.bind_evs', Rec.bind_val', fmul_evs, fpow_evs, unpackLE_evs, xr_mul_len, hu,
    F25519_n, e1, l1, l2]

theorem x25519M_evsF (kb ud : List UInt32) (hu : ud.length = 8) :
    (x25519M kb ud : Rec _).evs = x25519EvsF :=
  x25519End_evs (ladderM kb) _ (F25519.p - 2) (ladderM_evs kb) ud hu

/-- **The trace of X25519 does not depend on the scalar or the u-coordinate**: for every scalar
word list and every 8-digit u-coordinate it is `x25519Evs`, the trace of an all-zero input. -/
theorem x25519M_evs (kb ud : List UInt32) (hu : ud.length = 8) :
    (x25519M kb ud : Rec _).evs = x25519Evs := by
  rw [x25519M_evsF kb ud hu, x25519Evs, x25519M_evsF _ _ List.length_replicate]

theorem x25519M_trace_eq (k k' u u' : ByteArray) :
    Leak.trace (x25519M (bytesW k 32) (digitsOf 8 (X25519.decodeU u)) : Rec _) =
      Leak.trace (x25519M (bytesW k' 32) (digitsOf 8 (X25519.decodeU u')) : Rec _) := by
  simp only [Leak.trace]
  rw [x25519M_evs _ _ (digitsOf_len _ _), x25519M_evs _ _ (digitsOf_len _ _)]

end Trace

/-- **X25519 as the binaries run it is RFC 7748 over `Nat`**, for every scalar and
u-coordinate. -/
theorem _root_.LeanTLS.X25519.x25519_eq_nat (k u : ByteArray) :
    X25519.x25519 k u = X25519.x25519Nat k u :=
  x25519M_eq (m := Id) k u

/-- **The instrumented run computes what the binaries compute**: the `Leak.Rec` run of the
fixed-width code (whose events `x25519M_evs` fixes) returns the same bytes as the `Id` run in
`X25519.x25519`, since both equal `x25519Nat` (`x25519M_eq` holds in every `Run` monad). -/
theorem _root_.LeanTLS.X25519.x25519_run_eq (k u : ByteArray) :
    X25519.x25519 k u =
      wordsBytes (x25519M (bytesW k 32) (digitsOf 8 (X25519.decodeU u)) : Rec _).val := by
  have h := x25519M_eq (m := Rec) k u
  rw [run_rec] at h
  rw [X25519.x25519_eq_nat, h]

end LeanTLS.CT
