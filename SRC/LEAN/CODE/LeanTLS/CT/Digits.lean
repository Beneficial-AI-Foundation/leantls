import LeanTLS.CT.Machine
/-!
# Fixed-length digit arithmetic and Montgomery multiplication

Numbers are little-endian lists of 32-bit digits of a public length. All code is written over
the abstract word interface of `LeanTLS.CT.Machine`; loops run over list positions, never over
values. Proved here, for the words of the only instance (`UInt32`), in every monad with `Run`
(so for the binaries' `Id` and the theorems' `Rec`):

* `macRow`, `addRow`, `subRow`: `t + d·b + c`, `a + b + c`, `a − b − c` with the final carry;
* `selRow`, `isZero`, `eqMask`, `negMask`: selection and comparison by masks;
* `condSub`: `t − q` if `t ≥ q`, else `t`, by a masked selection;
* `modAdd`, `modSub`: addition and subtraction modulo `p` for reduced inputs;
* `montMul` (operand scanning Montgomery multiplication): for an odd modulus `p < 2^(32n)` with
  `p·m' ≡ −1 (mod 2³²)` and reduced inputs, the result `r < p` satisfies
  `r·2^(32n) ≡ a·b (mod p)` (`montMul_spec`).

The events each function reports in `Rec` depend only on the lengths of its arguments
(`*_evs`).
-/
namespace LeanTLS.CT
open Leak

section Code
variable {m : Type → Type} [Monad m] {W : Type} [Word W] [Machine m W]

/-- `t + d·b + c` digit by digit over the digits of `t` (missing digits of `b` are 0), with the
final carry. -/
def macRow (d : W) : List W → List W → W → m (List W × W)
  | [], _, c => pure ([], c)
  | t :: ts, b, c => do
    let s ← Machine.mac d (b.headD (Word.lit 0)) t c
    let r ← macRow d ts b.tail s.2
    pure (s.1 :: r.1, r.2)

/-- `a + b + c` over the digits of `a`, with the final carry. -/
def addRow : List W → List W → W → m (List W × W)
  | [], _, c => pure ([], c)
  | a :: as, b, c => do
    let s ← Machine.adc a (b.headD (Word.lit 0)) c
    let r ← addRow as b.tail s.2
    pure (s.1 :: r.1, r.2)

/-- `a − b − c` over the digits of `a`, with the final borrow. -/
def subRow : List W → List W → W → m (List W × W)
  | [], _, c => pure ([], c)
  | a :: as, b, c => do
    let s ← Machine.sbb a (b.headD (Word.lit 0)) c
    let r ← subRow as b.tail s.2
    pure (s.1 :: r.1, r.2)

/-- Digit-wise `mask ? a : b`. -/
def selRow (k : W) : List W → List W → m (List W)
  | [], _ => pure []
  | a :: as, b => do
    let x ← Machine.sel k a (b.headD (Word.lit 0))
    let r ← selRow k as b.tail
    pure (x :: r)

/-- Digit-wise exclusive or. -/
def xorRow : List W → List W → m (List W)
  | [], _ => pure []
  | a :: as, b => do
    let x ← Machine.xor a (b.headD (Word.lit 0))
    let r ← xorRow as b.tail
    pure (x :: r)

/-- The or of `acc` and all digits. -/
def orAll (acc : W) : List W → m W
  | [] => pure acc
  | a :: as => do
    let x ← Machine.or acc a
    orAll x as

/-- All ones if `br` is 1, zero if it is 0. -/
def negMask (br : W) : m W := do
  let s ← Machine.sbb (Word.lit 0) (Word.lit 0) br
  pure s.1

/-- All ones if the number is zero. -/
def isZero (a : List W) : m W := do
  let o ← orAll (Word.lit 0) a
  let z ← Machine.nz o
  Machine.xor z (Word.lit 0xFFFFFFFF)

/-- All ones if the two numbers are equal. -/
def eqMask (a b : List W) : m W := do
  let x ← xorRow a b
  isZero x

/-- `t − q` if `t ≥ q`, else `t`: both are computed, the result is selected by a mask. -/
def condSub (t q : List W) : m (List W) := do
  let d ← subRow t q (Word.lit 0)
  let k ← negMask d.2
  selRow k t d.1

/-- `(a + b) mod p` for `a, b < p`. -/
def modAdd (p a b : List W) : m (List W) := do
  let s ← addRow a b (Word.lit 0)
  let r ← condSub (s.1 ++ [s.2]) (p ++ [Word.lit 0])
  pure (r.take p.length)

/-- `(a + p − b) mod p` for `a, b < p`. -/
def modSub (p a b : List W) : m (List W) := do
  let d ← subRow a b (Word.lit 0)
  let k ← negMask d.2
  let pm ← selRow k p (p.map fun _ => Word.lit 0)
  let s ← addRow d.1 pm (Word.lit 0)
  pure s.1

/-- One round of Montgomery multiplication: `(t + aᵢ·b + u·p) / 2³²` with `u = t₀·m' mod 2³²`. -/
def montRound (p b : List W) (m' : W) (t : List W) (ai : W) : m (List W) := do
  let t1 ← macRow ai t b (Word.lit 0)
  let u ← Machine.mac (t1.1.headD (Word.lit 0)) m' (Word.lit 0) (Word.lit 0)
  let t2 ← macRow u.1 t1.1 p (Word.lit 0)
  pure (t2.1.tail ++ [Word.lit 0])

def montLoop (p b : List W) (m' : W) : List W → List W → m (List W)
  | t, [] => pure t
  | t, a :: as => do
    let t' ← montRound p b m' t a
    montLoop p b m' t' as

/-- Montgomery product `a·b·2^(−32n) mod p` (`n` = number of digits of `p`). -/
def montMul (p : List W) (m' : W) (a b : List W) : m (List W) := do
  let t ← montLoop p b m' (List.replicate (p.length + 2) (Word.lit 0)) a
  let r ← condSub (t.take (p.length + 1)) (p ++ [Word.lit 0])
  pure (r.take p.length)

end Code

/-! ## Values -/

/-- The value of a little-endian digit list. -/
def val : List UInt32 → Nat
  | [] => 0
  | x :: xs => x.toNat + (4294967296 : Nat) * val xs

@[simp] theorem val_nil : val [] = 0 := rfl
@[simp] theorem val_cons (x : UInt32) (xs : List UInt32) : val (x :: xs) = x.toNat + (4294967296 : Nat) * val xs := rfl

theorem val_lt : ∀ l : List UInt32, val l < (4294967296 : Nat) ^ l.length
  | [] => by simp
  | x :: xs => by
    have hx := u32_lt x
    have ih := val_lt xs
    have h2 : (4294967296 : Nat) * val xs + (4294967296 : Nat) ≤ (4294967296 : Nat) * (4294967296 : Nat) ^ xs.length := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ih
    simp only [val_cons, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_comm ((4294967296 : Nat) ^ xs.length)]
    omega

theorem val_headD_tail (l : List UInt32) : val l = (l.headD 0).toNat + (4294967296 : Nat) * val l.tail := by
  cases l <;> simp

theorem val_append : ∀ l₁ l₂ : List UInt32, val (l₁ ++ l₂) = val l₁ + (4294967296 : Nat) ^ l₁.length * val l₂
  | [], l₂ => by simp
  | x :: xs, l₂ => by
    simp only [List.cons_append, val_cons, val_append xs l₂, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (4294967296 : Nat) ((4294967296 : Nat) ^ xs.length)]
    omega

theorem mod_digit (x y M : Nat) (hx : x < (4294967296 : Nat)) : (x + (4294967296 : Nat) * y) % ((4294967296 : Nat) * M) = x + (4294967296 : Nat) * (y % M) := by
  rw [Nat.mod_mul, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx,
    Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hx, Nat.zero_add]

theorem val_take : ∀ (l : List UInt32) (k : Nat), val (l.take k) = val l % (4294967296 : Nat) ^ k
  | [], k => by simp
  | x :: xs, 0 => by simp [Nat.mod_one]
  | x :: xs, k + 1 => by
    simp only [List.take_succ_cons, val_cons, val_take xs k, Nat.pow_succ]
    rw [Nat.mul_comm ((4294967296 : Nat) ^ k), mod_digit _ _ _ (u32_lt x)]

theorem val_take_of_lt (l : List UInt32) (k : Nat) (h : val l < (4294967296 : Nat) ^ k) : val (l.take k) = val l := by
  rw [val_take, Nat.mod_eq_of_lt h]

@[simp] theorem val_replicate_zero : ∀ k, val (List.replicate k 0) = 0
  | 0 => rfl
  | k + 1 => by simp [List.replicate_succ, val_replicate_zero k]

@[simp] theorem val_map_zero (l : List UInt32) : val (l.map fun _ => (0 : UInt32)) = 0 := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem val_eq_zero_iff : ∀ l : List UInt32, val l = 0 ↔ ∀ x ∈ l, x = 0
  | [] => by simp
  | x :: xs => by
    have := val_eq_zero_iff xs
    simp only [val_cons, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      refine ⟨UInt32.toNat_inj.mp (by simp; omega), this.mp (by omega)⟩
    · rintro ⟨rfl, h⟩; simp [this.mpr h]

theorem val_inj : ∀ (a b : List UInt32), a.length = b.length → val a = val b → a = b
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hl, hv => by
    simp only [val_cons] at hv
    have hx := u32_lt x; have hy := u32_lt y
    have h1 : x.toNat = y.toNat := by
      have := congrArg (· % (4294967296 : Nat)) hv
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this
      exact this
    have h2 : val xs = val ys := by omega
    rw [UInt32.toNat_inj.mp h1, val_inj xs ys (by simpa using hl) h2]

/-! ## The rows -/

section Specs
variable {m : Type → Type} [Monad m] [Tick m] [Run m]

theorem macRow_len (d : UInt32) : ∀ (t b : List UInt32) (c : UInt32),
    (Run.run (macRow d t b c : m _)).1.length = t.length
  | [], _, _ => by simp [macRow]
  | x :: ts, b, c => by simp [macRow, macRow_len d ts]

theorem macRow_spec (d : UInt32) : ∀ (t b : List UInt32) (c : UInt32), b.length ≤ t.length →
    val (Run.run (macRow d t b c : m _)).1 + (4294967296 : Nat) ^ t.length * (Run.run (macRow d t b c : m _)).2.toNat =
      val t + d.toNat * val b + c.toNat
  | [], b, c, hb => by
    cases b with
    | nil => simp [macRow]
    | cons _ _ => simp at hb
  | x :: ts, b, c, hb => by
    have ih := macRow_spec d ts b.tail (macW d (b.headD 0) x c).2 (by rw [List.length_tail]; simp only [List.length_cons] at hb; omega)
    simp only [macRow, Run.run_bind, Run.run_pure, run_mac, lit_u32]
    have hm := macW_spec d (b.headD 0) x c
    have hb' := val_headD_tail b
    simp only [val_cons, List.length_cons, Nat.pow_succ]
    generalize (Run.run (macRow d ts b.tail (macW d (b.headD 0) x c).2 : m _)) = r at ih ⊢
    generalize (macW d (b.headD 0) x c) = s at hm ih ⊢
    rw [hb']
    grind

theorem addRow_len : ∀ (a b : List UInt32) (c : UInt32),
    (Run.run (addRow a b c : m _)).1.length = a.length
  | [], _, _ => by simp [addRow]
  | x :: ts, b, c => by simp [addRow, addRow_len ts]

theorem addRow_spec : ∀ (a b : List UInt32) (c : UInt32), b.length ≤ a.length → c.toNat ≤ 1 →
    val (Run.run (addRow a b c : m _)).1 + (4294967296 : Nat) ^ a.length * (Run.run (addRow a b c : m _)).2.toNat =
      val a + val b + c.toNat ∧ (Run.run (addRow a b c : m _)).2.toNat ≤ 1
  | [], b, c, hb, hc => by
    cases b with
    | nil => simp [addRow, hc]
    | cons _ _ => simp at hb
  | x :: ts, b, c, hb, hc => by
    have ih := addRow_spec ts b.tail (adcW x (b.headD 0) c).2 (by rw [List.length_tail]; simp only [List.length_cons] at hb; omega)
      (adcW_carry _ _ _ hc)
    simp only [addRow, Run.run_bind, Run.run_pure, run_adc, lit_u32]
    have hm := adcW_spec x (b.headD 0) c
    have hb' := val_headD_tail b
    simp only [val_cons, List.length_cons, Nat.pow_succ]
    generalize (Run.run (addRow ts b.tail (adcW x (b.headD 0) c).2 : m _)) = r at ih ⊢
    generalize (adcW x (b.headD 0) c) = s at hm ih ⊢
    refine ⟨?_, ih.2⟩
    rw [hb']
    have := ih.1
    grind

theorem subRow_len : ∀ (a b : List UInt32) (c : UInt32),
    (Run.run (subRow a b c : m _)).1.length = a.length
  | [], _, _ => by simp [subRow]
  | x :: ts, b, c => by simp [subRow, subRow_len ts]

theorem subRow_spec : ∀ (a b : List UInt32) (c : UInt32), b.length ≤ a.length → c.toNat ≤ 1 →
    val (Run.run (subRow a b c : m _)).1 + val b + c.toNat =
      val a + (4294967296 : Nat) ^ a.length * (Run.run (subRow a b c : m _)).2.toNat ∧
      (Run.run (subRow a b c : m _)).2.toNat ≤ 1
  | [], b, c, hb, hc => by
    cases b with
    | nil => simp [subRow, hc]
    | cons _ _ => simp at hb
  | x :: ts, b, c, hb, hc => by
    have hm := sbbW_spec x (b.headD 0) c hc
    have ih := subRow_spec ts b.tail (sbbW x (b.headD 0) c).2 (by rw [List.length_tail]; simp only [List.length_cons] at hb; omega) hm.2
    simp only [subRow, Run.run_bind, Run.run_pure, run_sbb, lit_u32]
    have hb' := val_headD_tail b
    simp only [val_cons, List.length_cons, Nat.pow_succ]
    generalize (Run.run (subRow ts b.tail (sbbW x (b.headD 0) c).2 : m _)) = r at ih ⊢
    generalize (sbbW x (b.headD 0) c) = s at hm ih ⊢
    refine ⟨?_, ih.2⟩
    rw [hb']
    have := ih.1; have := hm.1
    grind

theorem selRow_spec (β : Bool) : ∀ (a b : List UInt32), a.length = b.length →
    Run.run (selRow (maskOf β) a b : m _) = if β then a else b
  | [], [], _ => by cases β <;> simp [selRow]
  | x :: xs, y :: ys, h => by
    simp only [selRow, Run.run_bind, Run.run_pure, run_sel, lit_u32, selW_mask, List.headD_cons,
      List.tail_cons, selRow_spec β xs ys (by simpa using h)]
    cases β <;> simp

theorem selRow_len (k : UInt32) : ∀ (a b : List UInt32),
    (Run.run (selRow k a b : m _)).length = a.length
  | [], _ => by simp [selRow]
  | x :: xs, b => by simp [selRow, selRow_len k xs]

theorem orAll_spec : ∀ (acc : UInt32) (l : List UInt32),
    Run.run (orAll acc l : m _) = 0 ↔ acc = 0 ∧ val l = 0
  | acc, [] => by simp [orAll]
  | acc, x :: xs => by
    simp only [orAll, Run.run_bind, run_or, orAll_spec (acc ||| x) xs]
    have hor : acc ||| x = 0 ↔ acc = 0 ∧ x = 0 := by
      constructor
      · intro h
        have := congrArg UInt32.toNat h
        rw [UInt32.toNat_or, UInt32.toNat_zero, Nat.or_eq_zero_iff] at this
        exact ⟨UInt32.toNat_inj.mp this.1, UInt32.toNat_inj.mp this.2⟩
      · rintro ⟨rfl, rfl⟩; rfl
    rw [hor, val_cons]
    have : x = 0 ↔ x.toNat = 0 := ⟨fun h => by simp [h], fun h => UInt32.toNat_inj.mp (by simp [h])⟩
    rw [this]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, by omega⟩, by omega⟩

theorem maskOf_not (b : Bool) : maskOf b ^^^ 0xFFFFFFFF = maskOf (!b) := by
  cases b <;> decide

theorem isZero_spec (a : List UInt32) : Run.run (isZero a : m _) = maskOf (val a = 0) := by
  simp only [isZero, Run.run_bind, run_xor, run_nz, lit_u32, nzW_eq, maskOf_not]
  congr 1
  have := (orAll_spec (m := m) 0 a)
  by_cases h : val a = 0 <;> simp_all

theorem xorRow_zero : ∀ (a b : List UInt32), a.length = b.length →
    (val (Run.run (xorRow a b : m _)) = 0 ↔ a = b)
  | [], [], _ => by simp [xorRow]
  | x :: xs, y :: ys, h => by
    simp only [xorRow, Run.run_bind, Run.run_pure, run_xor, lit_u32, List.headD_cons,
      List.tail_cons, val_cons, List.cons.injEq]
    rw [← xorRow_zero xs ys (by simpa using h)]
    rw [← UInt32.xor_eq_zero_iff (a := x)]
    have : x ^^^ y = 0 ↔ (x ^^^ y).toNat = 0 :=
      ⟨fun e => by simp [e], fun e => UInt32.toNat_inj.mp (by simp [e])⟩
    rw [this]; omega

theorem eqMask_spec (a b : List UInt32) (h : a.length = b.length) :
    Run.run (eqMask a b : m _) = maskOf (a = b) := by
  simp only [eqMask, Run.run_bind, isZero_spec, xorRow_zero a b h]

theorem negMask_spec (br : UInt32) (h : br.toNat ≤ 1) :
    Run.run (negMask br : m _) = maskOf (br.toNat = 1) := by
  simp only [negMask, Run.run_bind, Run.run_pure, run_sbb, lit_u32]
  have hs := sbbW_spec 0 0 br h
  have hl := u32_lt (sbbW 0 0 br).1
  simp only [UInt32.toNat_zero] at hs
  apply UInt32.toNat_inj.mp
  by_cases h1 : br.toNat = 1
  · simp only [h1, decide_true, maskOf, ↓reduceIte]
    have : (sbbW 0 0 br).2.toNat = 1 := by omega
    show _ = 4294967295
    omega
  · simp only [h1, decide_false, maskOf, Bool.false_eq_true, ↓reduceIte, UInt32.toNat_zero]
    omega

/-- `condSub t q` is `t − q` if `t ≥ q`, else `t`. -/
theorem condSub_spec (t q : List UInt32) (h : q.length = t.length) :
    (Run.run (condSub t q : m _)).length = t.length ∧
    val (Run.run (condSub t q : m _)) = if val t < val q then val t else val t - val q := by
  simp only [condSub, Run.run_bind, lit_u32]
  have hs := subRow_spec (m := m) t q 0 (by omega) (by simp)
  have hl := subRow_len (m := m) t q 0
  have hr := val_lt (Run.run (subRow t q 0 : m _)).1
  have ht := val_lt t
  rw [hl] at hr
  generalize Run.run (subRow t q 0 : m _) = d at hs hl hr
  rw [negMask_spec d.2 hs.2, selRow_spec _ t d.1 hl.symm]
  simp only [UInt32.toNat_zero, Nat.add_zero] at hs
  by_cases hb : d.2.toNat = 1
  · have : val t < val q := by rw [hb, Nat.mul_one] at hs; omega
    simp only [hb, decide_true, ↓reduceIte, this]
    constructor <;> simp
  · have hb0 : d.2.toNat = 0 := by omega
    have : ¬ val t < val q := by rw [hb0, Nat.mul_zero] at hs; omega
    rw [hb0, Nat.mul_zero] at hs
    simp only [hb, decide_false, Bool.false_eq_true, ↓reduceIte, this]
    exact ⟨hl, by omega⟩

theorem condSub_len (t q : List UInt32) : (Run.run (condSub t q : m _)).length = t.length := by
  simp [condSub, selRow_len]

/-- **Modular addition.** -/
theorem modAdd_spec (p a b : List UInt32) (ha : a.length = p.length) (hb : b.length = p.length)
    (hva : val a < val p) (hvb : val b < val p) :
    (Run.run (modAdd p a b : m _)).length = p.length ∧
    val (Run.run (modAdd p a b : m _)) = (val a + val b) % val p := by
  simp only [modAdd, Run.run_bind, Run.run_pure, lit_u32]
  have hs := addRow_spec (m := m) a b 0 (by omega) (by simp)
  have hl := addRow_len (m := m) a b 0
  generalize Run.run (addRow a b 0 : m _) = s at hs hl
  have hc := condSub_spec (m := m) (s.1 ++ [s.2]) (p ++ [0]) (by simp [hl, ha])
  have hp := val_lt p
  have e1 : val (s.1 ++ [s.2]) = val a + val b := by
    rw [val_append, hl, ha]; simp only [val_cons, val_nil, Nat.mul_zero, Nat.add_zero]
    rw [ha] at hs; simpa using hs.1
  have e2 : val (p ++ [0]) = val p := by rw [val_append]; simp
  rw [e1, e2] at hc
  have hv : val (Run.run (condSub (s.1 ++ [s.2]) (p ++ [0]) : m _)) = (val a + val b) % val p := by
    rw [hc.2]
    split
    · rw [Nat.mod_eq_of_lt (by assumption)]
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨by simp [hc.1, hl, ha], ?_⟩
  rw [val_take_of_lt _ _ (by rw [hv]; exact Nat.lt_trans (Nat.mod_lt _ (by omega)) hp), hv]

/-- **Modular subtraction**: `(a + p − b) mod p`. -/
theorem modSub_spec (p a b : List UInt32) (ha : a.length = p.length) (hb : b.length = p.length)
    (hva : val a < val p) (hvb : val b < val p) :
    (Run.run (modSub p a b : m _)).length = p.length ∧
    val (Run.run (modSub p a b : m _)) = (val a + val p - val b) % val p := by
  simp only [modSub, Run.run_bind, Run.run_pure, lit_u32]
  have hs := subRow_spec (m := m) a b 0 (by omega) (by simp)
  have hl := subRow_len (m := m) a b 0
  have hd := val_lt (Run.run (subRow a b 0 : m _)).1
  generalize Run.run (subRow a b 0 : m _) = d at hs hl hd
  rw [negMask_spec d.2 hs.2, selRow_spec _ p _ (by simp)]
  simp only [UInt32.toNat_zero, Nat.add_zero] at hs
  rw [hl, ha] at hd; rw [ha] at hs
  have hp := val_lt p
  have hs1 := hs.1
  by_cases hbr : d.2.toNat = 1
  · simp only [hbr, decide_true, ↓reduceIte]
    rw [hbr, Nat.mul_one] at hs1
    have h2 := addRow_spec (m := m) d.1 p 0 (by omega) (by simp)
    have h3 := val_lt (Run.run (addRow d.1 p 0 : m _)).1
    rw [addRow_len, hl, ha] at h3; rw [hl, ha] at h2
    simp only [UInt32.toNat_zero, Nat.add_zero] at h2
    refine ⟨by rw [addRow_len, hl, ha], ?_⟩
    generalize Run.run (addRow d.1 p 0 : m _) = s at h2 h3
    have h21 := h2.1
    rw [Nat.mod_eq_of_lt (by omega)]
    rcases (show s.2.toNat = 0 ∨ s.2.toNat = 1 by omega) with h | h <;>
      rw [h] at h21 <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at h21 <;> omega
  · have hb0 : d.2.toNat = 0 := by omega
    simp only [hbr, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [hb0, Nat.mul_zero] at hs1
    have h2 := addRow_spec (m := m) d.1 (p.map fun _ => 0) 0 (by simp; omega) (by simp)
    have h3 := val_lt (Run.run (addRow d.1 (p.map fun _ => 0) 0 : m _)).1
    rw [addRow_len, hl, ha] at h3; rw [hl, ha] at h2
    simp only [UInt32.toNat_zero, Nat.add_zero, val_map_zero] at h2
    refine ⟨by rw [addRow_len, hl, ha], ?_⟩
    generalize Run.run (addRow d.1 (p.map fun _ => 0) 0 : m _) = s at h2 h3
    have h21 := h2.1
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rcases (show s.2.toNat = 0 ∨ s.2.toNat = 1 by omega) with h | h <;>
      rw [h] at h21 <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.add_zero] at h21 <;> omega

/-! ## Montgomery multiplication -/

/-- The Montgomery parameters of a modulus `p` given by its digits `pd` (`n` digits). -/
structure MontOk (pd : List UInt32) (m' : UInt32) : Prop where
  odd : val pd % 2 = 1
  pos : 1 < val pd
  inv : (val pd * m'.toNat + 1) % (4294967296 : Nat) = 0

theorem montRound_len (p b : List UInt32) (m' : UInt32) (t : List UInt32) (ai : UInt32)
    (ht : t ≠ []) : (Run.run (montRound p b m' t ai : m _)).length = t.length := by
  simp only [montRound, Run.run_bind, Run.run_pure, lit_u32, run_mac]
  rw [List.length_append, List.length_tail, macRow_len, macRow_len]
  have : t.length ≠ 0 := by simpa using ht
  simp; omega

/-- One round: the new value times `2³²` is `t + aᵢ·b + u·p` for some `u`, and stays `< 2p`. -/
theorem montRound_spec (p b : List UInt32) (m' : UInt32) (hM : MontOk p m') (t : List UInt32)
    (ai : UInt32) (ht : t.length = p.length + 2) (hb : b.length ≤ p.length) (hvb : val b < val p)
    (hvt : val t < 2 * val p) :
    ∃ u, val (Run.run (montRound p b m' t ai : m _)) * (4294967296 : Nat) = val t + ai.toNat * val b + u * val p ∧
      val (Run.run (montRound p b m' t ai : m _)) < 2 * val p := by
  simp only [montRound, Run.run_bind, Run.run_pure, lit_u32, run_mac]
  have hp := val_lt p
  have hai := u32_lt ai
  have hBp : (4294967296 : Nat) ^ (p.length + 2) = (4294967296 : Nat) * (4294967296 : Nat) * (4294967296 : Nat) ^ p.length := by
    rw [Nat.pow_add]; simp [Nat.mul_comm]
  -- first row: no carry
  have h1 := macRow_spec (m := m) ai t b 0 (by omega)
  have l1 := macRow_len (m := m) ai t b 0
  have hab : ai.toNat * val b ≤ ((4294967296 : Nat) - 1) * val p :=
    Nat.mul_le_mul (by omega) (Nat.le_of_lt hvb)
  generalize Run.run (macRow ai t b 0 : m _) = r1 at h1 l1
  simp only [UInt32.toNat_zero, Nat.add_zero] at h1
  rw [ht] at h1
  have h4 : 4294967297 * val p ≤ (4294967296 : Nat) * (4294967296 : Nat) * (4294967296 : Nat) ^ p.length :=
    Nat.mul_le_mul (by decide) (Nat.le_of_lt hp)
  have c1 : r1.2.toNat = 0 := by
    rcases Nat.lt_or_ge r1.2.toNat 1 with h | h
    · omega
    · exfalso
      have := Nat.mul_le_mul_left ((4294967296 : Nat) ^ (p.length + 2)) h
      rw [hBp] at *
      omega
  rw [c1, Nat.mul_zero, Nat.add_zero] at h1
  -- the multiplier u
  generalize hu : (macW (r1.1.headD 0) m' 0 0).1 = u
  have hum := macW_spec (r1.1.headD 0) m' 0 0
  rw [hu] at hum
  simp only [UInt32.toNat_zero, Nat.add_zero] at hum
  have hU := u32_lt u
  -- second row
  have h2 := macRow_spec (m := m) u r1.1 p 0 (by omega)
  have l2 := macRow_len (m := m) u r1.1 p 0
  generalize Run.run (macRow u r1.1 p 0 : m _) = r2 at h2 l2
  simp only [UInt32.toNat_zero, Nat.add_zero] at h2
  rw [l1, ht] at h2
  have hup : u.toNat * val p ≤ ((4294967296 : Nat) - 1) * val p := Nat.mul_le_mul_right _ (by omega)
  have hsum : val r1.1 + u.toNat * val p < 2 * (4294967296 : Nat) * val p := by
    have : val r1.1 < 2 * val p + (4294967296 : Nat) * val p - val p := by
      have : ((4294967296 : Nat) - 1) * val p = (4294967296 : Nat) * val p - val p := Nat.sub_one_mul _ _
      omega
    have : ((4294967296 : Nat) - 1) * val p = (4294967296 : Nat) * val p - val p := Nat.sub_one_mul _ _
    have : 2 * (4294967296 : Nat) * val p = 2 * ((4294967296 : Nat) * val p) := by rw [Nat.mul_assoc]
    omega
  have h5 : 2 * (4294967296 : Nat) * val p ≤ (4294967296 : Nat) * (4294967296 : Nat) * (4294967296 : Nat) ^ p.length := by
    exact Nat.mul_le_mul (by decide) (Nat.le_of_lt hp)
  have c2 : r2.2.toNat = 0 := by
    rcases Nat.lt_or_ge r2.2.toNat 1 with h | h
    · omega
    · exfalso
      have := Nat.mul_le_mul_left ((4294967296 : Nat) ^ (p.length + 2)) h
      rw [hBp] at *
      omega
  rw [c2, Nat.mul_zero, Nat.add_zero] at h2
  -- the low digit of t1 + u·p is zero
  have hdiv : (val r1.1 + u.toNat * val p) % (4294967296 : Nat) = 0 := by
    have hj : val p * m'.toNat + 1 = (4294967296 : Nat) * ((val p * m'.toNat + 1) / (4294967296 : Nat)) :=
      (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hM.inv)).symm
    have hR := val_headD_tail r1.1
    generalize (macW (r1.1.headD 0) m' 0 0).2.toNat = k at hum
    generalize (val p * m'.toNat + 1) / (4294967296 : Nat) = J at hj
    have key : val r1.1 + u.toNat * val p + (4294967296 : Nat) * (k * val p) =
        (4294967296 : Nat) * ((r1.1.headD 0).toNat * J + val r1.1.tail) := by grind
    rw [← Nat.add_mul_mod_self_left (val r1.1 + u.toNat * val p) (4294967296 : Nat) (k * val p), key,
      Nat.mul_mod_right]
  have hhead : r2.1.headD 0 = 0 := by
    have : val r2.1 % (4294967296 : Nat) = 0 := by rw [h2]; exact hdiv
    rw [val_headD_tail, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (u32_lt _)] at this
    exact UInt32.toNat_inj.mp (by simpa using this)
  have hval : val (r2.1.tail ++ [0]) * (4294967296 : Nat) = val r2.1 := by
    rw [val_append]; simp only [val_cons, val_nil, UInt32.toNat_zero, Nat.mul_zero, Nat.add_zero]
    rw [val_headD_tail r2.1, hhead]; simp [Nat.mul_comm]
  refine ⟨u.toNat, by rw [hval, h2, h1], ?_⟩
  -- bound: (t + aᵢ b + u p) / B < 2p
  have : val (r2.1.tail ++ [0]) * (4294967296 : Nat) < 2 * val p * (4294967296 : Nat) := by
    rw [hval, h2, Nat.mul_comm (2 * val p), ← Nat.mul_assoc]; omega
  exact Nat.lt_of_mul_lt_mul_right this

theorem montLoop_spec (p b : List UInt32) (m' : UInt32) (hM : MontOk p m')
    (hb : b.length ≤ p.length) (hvb : val b < val p) : ∀ (a t : List UInt32),
    t.length = p.length + 2 → val t < 2 * val p →
    (Run.run (montLoop p b m' t a : m _)).length = p.length + 2 ∧
    val (Run.run (montLoop p b m' t a : m _)) < 2 * val p ∧
    ∃ U, val (Run.run (montLoop p b m' t a : m _)) * (4294967296 : Nat) ^ a.length = val t + val a * val b + U * val p
  | [], t, ht, hvt => ⟨by simp [montLoop, ht], by simp [montLoop, hvt], 0, by simp [montLoop]⟩
  | x :: xs, t, ht, hvt => by
    simp only [montLoop, Run.run_bind]
    obtain ⟨u, hu, hlt⟩ := montRound_spec (m := m) p b m' hM t x ht hb hvb hvt
    have hl := montRound_len (m := m) p b m' t x (by intro h; simp [h] at ht)
    rw [ht] at hl
    obtain ⟨l2, v2, U, hU⟩ := montLoop_spec p b m' hM hb hvb xs _ hl hlt
    refine ⟨l2, v2, u + (4294967296 : Nat) * U, ?_⟩
    simp only [List.length_cons, Nat.pow_succ, val_cons]
    generalize Run.run (montLoop p b m' (Run.run (montRound p b m' t x : m _)) xs : m _) = r at hU ⊢
    generalize Run.run (montRound p b m' t x : m _) = t' at hU hu
    grind

/-- **Montgomery multiplication.** For reduced inputs of `n` digits (`n` = digits of `p`), the
result has `n` digits, is reduced, and is `a·b·2^(−32n) mod p`. -/
theorem montMul_spec (p : List UInt32) (m' : UInt32) (hM : MontOk p m') (a b : List UInt32)
    (ha : a.length = p.length) (hb : b.length = p.length) (hva : val a < val p) (hvb : val b < val p) :
    (Run.run (montMul p m' a b : m _)).length = p.length ∧
    val (Run.run (montMul p m' a b : m _)) < val p ∧
    val (Run.run (montMul p m' a b : m _)) * (4294967296 : Nat) ^ p.length % val p = val a * val b % val p := by
  simp only [montMul, Run.run_bind, Run.run_pure, lit_u32]
  obtain ⟨hl, hv, U, hU⟩ := montLoop_spec (m := m) p b m' hM (by omega) hvb a
    (List.replicate (p.length + 2) 0) (by simp) (by simp; have := hM.pos; omega)
  generalize Run.run (montLoop p b m' (List.replicate (p.length + 2) 0) a : m _) = t at hl hv hU
  simp only [val_replicate_zero, Nat.zero_add, ha] at hU
  have hp := val_lt p
  have hpp : 2 * val p ≤ (4294967296 : Nat) ^ (p.length + 1) := by
    rw [Nat.pow_succ]
    have := Nat.mul_le_mul_left 2 (Nat.le_of_lt hp)
    have : 2 * (4294967296 : Nat) ^ p.length ≤ (4294967296 : Nat) ^ p.length * (4294967296 : Nat) := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have htk : val (t.take (p.length + 1)) = val t := val_take_of_lt _ _ (by omega)
  have hc := condSub_spec (m := m) (t.take (p.length + 1)) (p ++ [0]) (by simp [hl])
  have e2 : val (p ++ [0]) = val p := by rw [val_append]; simp
  rw [htk, e2] at hc
  have hr : val (Run.run (condSub (t.take (p.length + 1)) (p ++ [0]) : m _)) < val p ∧
      val (Run.run (condSub (t.take (p.length + 1)) (p ++ [0]) : m _)) % val p = val t % val p := by
    rw [hc.2]
    split
    · exact ⟨by assumption, rfl⟩
    · exact ⟨by omega, (Nat.mod_eq_sub_mod (by omega)).symm⟩
  generalize Run.run (condSub (t.take (p.length + 1)) (p ++ [0]) : m _) = r at hr hc
  have hrk : val (r.take p.length) = val r := val_take_of_lt _ _ (by omega)
  refine ⟨by simp [hc.1, hl], by rw [hrk]; exact hr.1, ?_⟩
  rw [hrk, Nat.mul_mod, hr.2, ← Nat.mul_mod, hU, Nat.add_mul_mod_self_right]

end Specs

/-! ## Events -/

section Evs

theorem macRow_evs (d : UInt32) : ∀ (t b : List UInt32) (c : UInt32),
    (macRow d t b c : Rec _).evs = List.replicate t.length (.op "mac")
  | [], _, _ => rfl
  | x :: ts, b, c => by
    simp [macRow, macRow_evs d ts, List.replicate_succ]

theorem addRow_evs : ∀ (a b : List UInt32) (c : UInt32),
    (addRow a b c : Rec _).evs = List.replicate a.length (.op "adc")
  | [], _, _ => rfl
  | x :: ts, b, c => by simp [addRow, addRow_evs ts, List.replicate_succ]

theorem subRow_evs : ∀ (a b : List UInt32) (c : UInt32),
    (subRow a b c : Rec _).evs = List.replicate a.length (.op "sbb")
  | [], _, _ => rfl
  | x :: ts, b, c => by simp [subRow, subRow_evs ts, List.replicate_succ]

theorem selRow_evs (k : UInt32) : ∀ (a b : List UInt32),
    (selRow k a b : Rec _).evs = List.replicate a.length (.op "sel")
  | [], _ => rfl
  | x :: ts, b => by simp [selRow, selRow_evs k ts, List.replicate_succ]

theorem xorRow_evs : ∀ (a b : List UInt32),
    (xorRow a b : Rec _).evs = List.replicate a.length (.op "xor")
  | [], _ => rfl
  | x :: ts, b => by simp [xorRow, xorRow_evs ts, List.replicate_succ]

theorem orAll_evs : ∀ (acc : UInt32) (l : List UInt32),
    (orAll acc l : Rec _).evs = List.replicate l.length (.op "or")
  | _, [] => rfl
  | acc, x :: ts => by simp [orAll, orAll_evs _ ts, List.replicate_succ]

/-- The events of `isZero` on `n` digits. -/
def isZeroEvs (n : Nat) : List Ev := List.replicate n (.op "or") ++ [.op "nz", .op "xor"]

theorem isZero_evs (a : List UInt32) : (isZero a : Rec _).evs = isZeroEvs a.length := by
  simp [isZero, orAll_evs, isZeroEvs]

theorem eqMask_evs (a b : List UInt32) :
    (eqMask a b : Rec _).evs = List.replicate a.length (.op "xor") ++ isZeroEvs a.length := by
  simp only [eqMask, Rec.bind_evs, xorRow_evs, isZero_evs]
  congr 2
  show (Run.run (xorRow a b : Rec _)).length = a.length
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih => simp [xorRow]; exact ih b.tail

def condSubEvs (n : Nat) : List Ev :=
  List.replicate n (.op "sbb") ++ [.op "sbb"] ++ List.replicate n (.op "sel")

theorem negMask_evs (br : UInt32) : (negMask br : Rec _).evs = [.op "sbb"] := rfl

theorem condSub_evs (t q : List UInt32) : (condSub t q : Rec _).evs = condSubEvs t.length := by
  simp [condSub, subRow_evs, selRow_evs, negMask_evs, condSubEvs]

def modAddEvs (n : Nat) : List Ev := List.replicate n (.op "adc") ++ condSubEvs (n + 1)

theorem modAdd_evs (p a b : List UInt32) :
    (modAdd p a b : Rec _).evs = modAddEvs a.length := by
  simp only [modAdd, Rec.bind_evs, addRow_evs, condSub_evs, Rec.pure_evs, List.append_nil,
    modAddEvs]
  congr 2
  have := addRow_len (m := Rec) a b 0
  simp only [run_rec] at this
  simp [this]

def modSubEvs (n : Nat) : List Ev :=
  List.replicate n (.op "sbb") ++ [.op "sbb"] ++ List.replicate n (.op "sel") ++
    List.replicate n (.op "adc")

theorem modSub_evs (p a b : List UInt32) (h : a.length = p.length) :
    (modSub p a b : Rec _).evs = modSubEvs a.length := by
  simp only [modSub, Rec.bind_evs, subRow_evs, negMask_evs, selRow_evs, addRow_evs,
    Rec.pure_evs, List.append_nil, modSubEvs, List.append_assoc]
  have := subRow_len (m := Rec) a b 0
  simp only [run_rec] at this
  simp [this, h]

def montRoundEvs (L : Nat) : List Ev :=
  List.replicate L (.op "mac") ++ [.op "mac"] ++ List.replicate L (.op "mac")

theorem montRound_evs (p b : List UInt32) (m' : UInt32) (t : List UInt32) (ai : UInt32) :
    (montRound p b m' t ai : Rec _).evs = montRoundEvs t.length := by
  simp only [montRound, Rec.bind_evs, macRow_evs, evs_mac, Rec.pure_evs, List.append_nil,
    montRoundEvs, List.append_assoc]
  have := macRow_len (m := Rec) ai t b 0
  simp only [run_rec, lit_u32] at this
  simp [this]

theorem montLoop_evs (p b : List UInt32) (m' : UInt32) : ∀ (a t : List UInt32), t ≠ [] →
    (montLoop p b m' t a : Rec _).evs = (List.replicate a.length (montRoundEvs t.length)).flatten
  | [], _, _ => rfl
  | x :: xs, t, ht => by
    simp only [montLoop, Rec.bind_evs, montRound_evs, List.length_cons, List.replicate_succ,
      List.flatten_cons]
    have hl := montRound_len (m := Rec) p b m' t x ht
    simp only [run_rec] at hl
    rw [montLoop_evs p b m' xs _ (by intro h; rw [h] at hl; simp at hl; exact ht (List.eq_nil_of_length_eq_zero hl.symm)), hl]

def montMulEvs (n k : Nat) : List Ev :=
  (List.replicate k (montRoundEvs (n + 2))).flatten ++ condSubEvs (n + 1)

theorem montLoop_len {m : Type → Type} [Monad m] [Tick m] [Run m] (p b : List UInt32) (m' : UInt32) :
    ∀ (a t : List UInt32), t ≠ [] → (Run.run (montLoop p b m' t a : m _)).length = t.length
  | [], t, _ => by simp [montLoop]
  | x :: xs, t, ht => by
    simp only [montLoop, Run.run_bind]
    have hl := montRound_len (m := m) p b m' t x ht
    rw [montLoop_len p b m' xs _ (by intro e; rw [e] at hl; simp at hl; exact ht (List.eq_nil_of_length_eq_zero hl.symm)), hl]

/-- **The events of a Montgomery multiplication depend only on the lengths.** -/
theorem montMul_evs (p : List UInt32) (m' : UInt32) (a b : List UInt32) :
    (montMul p m' a b : Rec _).evs = montMulEvs p.length a.length := by
  simp only [montMul, Rec.bind_evs, Rec.pure_evs, List.append_nil, condSub_evs, montMulEvs]
  rw [montLoop_evs _ _ _ _ _ (by simp)]
  have := montLoop_len (m := Rec) p b m' a (List.replicate (p.length + 2) 0) (by simp)
  simp only [run_rec, List.length_replicate] at this
  simp only [List.length_replicate, lit_u32, List.length_take, this]
  congr 2
  omega

end Evs

end LeanTLS.CT
