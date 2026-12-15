import LeanTLS.Leak
/-!
# The word interface of the constant-time arithmetic

The secret-handling arithmetic (`LeanTLS.CT.*`: field and scalar arithmetic for P-256, P-384 and
Curve25519, the X25519 ladder, P-256 point arithmetic, ECDSA signing, RSA private
exponentiation) is written once, generically over

* a monad `m` with `Leak.Tick` (the event log of `LeanTLS.Leak`), and
* an **abstract word type `W`**, of which the code knows nothing but the operations of
  `Machine m W` below and public constants (`Word.lit`).

Because `W` is a type variable in that code, a secret word cannot be compared, branched on,
converted to a `Nat`, or used as an index: no such operation exists on `W`. Every operation on
secret data is a call of a `Machine` operation, and the only instance, `tickMachine` (for every
monad with `Tick`, with `W = UInt32`), performs each one as `tick` followed by a few fixed-width
`UInt32`/`UInt64` instructions (`mac_def` … `pack_def`, by `rfl`). So *every operation emits a
tick by construction*. The binaries run the code in `Id` (ticks do nothing), the theorems in
`Leak.Rec` (ticks are recorded); `Run` gives both the same values (`Run.run`), so the value
theorems are proved once for both, and the binaries compute what the recorded run computes.

Words are 32-bit digits held in `UInt32`; products and carries are formed in `UInt64`, so a
digit product plus two digits never overflows (`(2³² − 1)² + 2·(2³² − 1) = 2⁶⁴ − 1`), and no
128-bit type is needed. No operation here uses `Nat` at run time.

What the model does not see: the time of one `UInt32`/`UInt64` instruction (assumed independent
of the values, which holds for these instructions on common 64-bit CPUs but is not a theorem),
memory allocation of list cells (independent of the values: lists have public lengths), and
what the Lean and C compilers do.
-/
namespace LeanTLS.CT
open Leak

-- The digit base 2³² is written as the numeral `(4294967296 : Nat)`, so that `omega` reads it. (It
-- was a `scoped notation "B"`; VeriLib's Lean Comparator refuses scoped notation in the files the
-- claimed proofs import.)

/-- Public constants of the word type. -/
class Word (W : Type) where
  lit : UInt32 → W

instance : Word UInt32 := ⟨id⟩

/-- The operations the constant-time code may perform on words. Each is a monadic action. -/
class Machine (m : Type → Type) (W : Type) where
  /-- `a·b + c + d` as `(low digit, high digit)`. -/
  mac : W → W → W → W → m (W × W)
  /-- `a + b + c` (`c ≤ 1`) as `(digit, carry)`. -/
  adc : W → W → W → m (W × W)
  /-- `a − b − c` (`c ≤ 1`) as `(digit, borrow)`. -/
  sbb : W → W → W → m (W × W)
  /-- bitwise exclusive or -/
  xor : W → W → m W
  /-- bitwise or -/
  or : W → W → m W
  /-- `a` where `mask` is all ones, `b` where it is zero (bitwise). -/
  sel : W → W → W → m W
  /-- all ones if the word is non-zero, else zero -/
  nz : W → m W
  /-- all ones if bit `i` (public) is set, else zero -/
  bit : W → Nat → m W
  /-- byte `i` (public) of the word -/
  byte : W → Nat → m W
  /-- `b₀ + 2⁸·b₁ + 2¹⁶·b₂ + 2²⁴·b₃` -/
  pack : W → W → W → W → m W

/-! ## The word instructions -/

def macW (a b c d : UInt32) : UInt32 × UInt32 :=
  let s := a.toUInt64 * b.toUInt64 + c.toUInt64 + d.toUInt64
  (s.toUInt32, (s >>> 32).toUInt32)

def adcW (a b c : UInt32) : UInt32 × UInt32 :=
  let s := a.toUInt64 + b.toUInt64 + c.toUInt64
  (s.toUInt32, (s >>> 32).toUInt32)

def sbbW (a b c : UInt32) : UInt32 × UInt32 :=
  let s := (a.toUInt64 + 0x100000000) - (b.toUInt64 + c.toUInt64)
  (s.toUInt32, (1 : UInt32) - (s >>> 32).toUInt32)

def selW (mask a b : UInt32) : UInt32 := b ^^^ ((a ^^^ b) &&& mask)

def nzW (x : UInt32) : UInt32 := (0 : UInt32) - ((x.toUInt64 + 0xFFFFFFFF) >>> 32).toUInt32

def bitW (x : UInt32) (i : Nat) : UInt32 := (0 : UInt32) - ((x >>> i.toUInt32) &&& 1)

def byteW (x : UInt32) (i : Nat) : UInt32 := (x >>> (8 * i).toUInt32) &&& 0xFF

def packW (b0 b1 b2 b3 : UInt32) : UInt32 := b0 + b1 * 0x100 + b2 * 0x10000 + b3 * 0x1000000

/-- **The only instance**: for every monad with `Tick`, each operation reports one event and then
runs its word instructions. -/
instance tickMachine {m : Type → Type} [Monad m] [Tick m] : Machine m UInt32 where
  mac a b c d := do Tick.tick (.op "mac"); pure (macW a b c d)
  adc a b c := do Tick.tick (.op "adc"); pure (adcW a b c)
  sbb a b c := do Tick.tick (.op "sbb"); pure (sbbW a b c)
  xor a b := do Tick.tick (.op "xor"); pure (a ^^^ b)
  or a b := do Tick.tick (.op "or"); pure (a ||| b)
  sel mask a b := do Tick.tick (.op "sel"); pure (selW mask a b)
  nz x := do Tick.tick (.op "nz"); pure (nzW x)
  bit x i := do Tick.tick (.op "bit"); pure (bitW x i)
  byte x i := do Tick.tick (.op "byte"); pure (byteW x i)
  pack a b c d := do Tick.tick (.op "pack"); pure (packW a b c d)

section Defs
variable {m : Type → Type} [Monad m] [Tick m]
theorem mac_def (a b c d : UInt32) :
    (Machine.mac a b c d : m (UInt32 × UInt32)) = (do Tick.tick (.op "mac"); pure (macW a b c d)) := rfl
theorem adc_def (a b c : UInt32) :
    (Machine.adc a b c : m (UInt32 × UInt32)) = (do Tick.tick (.op "adc"); pure (adcW a b c)) := rfl
theorem sbb_def (a b c : UInt32) :
    (Machine.sbb a b c : m (UInt32 × UInt32)) = (do Tick.tick (.op "sbb"); pure (sbbW a b c)) := rfl
theorem xor_def (a b : UInt32) :
    (Machine.xor a b : m UInt32) = (do Tick.tick (.op "xor"); pure (a ^^^ b)) := rfl
theorem or_def (a b : UInt32) :
    (Machine.or a b : m UInt32) = (do Tick.tick (.op "or"); pure (a ||| b)) := rfl
theorem sel_def (mask a b : UInt32) :
    (Machine.sel mask a b : m UInt32) = (do Tick.tick (.op "sel"); pure (selW mask a b)) := rfl
theorem nz_def (x : UInt32) :
    (Machine.nz x : m UInt32) = (do Tick.tick (.op "nz"); pure (nzW x)) := rfl
theorem bit_def (x : UInt32) (i : Nat) :
    (Machine.bit x i : m UInt32) = (do Tick.tick (.op "bit"); pure (bitW x i)) := rfl
theorem byte_def (x : UInt32) (i : Nat) :
    (Machine.byte x i : m UInt32) = (do Tick.tick (.op "byte"); pure (byteW x i)) := rfl
theorem pack_def (a b c d : UInt32) :
    (Machine.pack a b c d : m UInt32) = (do Tick.tick (.op "pack"); pure (packW a b c d)) := rfl
end Defs

/-- The binaries' instance is `tickMachine` in `Id`. -/
theorem machine_id : (inferInstance : Machine Id UInt32) = tickMachine := rfl
/-- The theorems' instance is `tickMachine` in `Leak.Rec`. -/
theorem machine_rec : (inferInstance : Machine Rec UInt32) = tickMachine := rfl

/-! ## Running: `Id` and `Rec` compute the same values -/

/-- A monad whose computations have a value, with `pure` and `bind` computing it as usual. -/
class Run (m : Type → Type) [Monad m] where
  run : {α : Type} → m α → α
  run_pure : ∀ {α : Type} (a : α), run (pure a : m α) = a
  run_bind : ∀ {α β : Type} (x : m α) (f : α → m β), run (x >>= f) = run (f (run x))

attribute [simp] Run.run_pure Run.run_bind

instance : Run Id where
  run := Id.run
  run_pure _ := rfl
  run_bind _ _ := rfl

instance : Run Rec where
  run x := x.val
  run_pure _ := rfl
  run_bind _ _ := rfl

@[simp] theorem run_id {α : Type} (x : Id α) : Run.run x = Id.run x := rfl
@[simp] theorem run_rec {α : Type} (x : Rec α) : Run.run x = x.val := rfl

section RunOps
variable {m : Type → Type} [Monad m] [Tick m] [Run m]
@[simp] theorem run_mac (a b c d : UInt32) : Run.run (Machine.mac a b c d : m _) = macW a b c d := by
  simp [mac_def]
@[simp] theorem run_adc (a b c : UInt32) : Run.run (Machine.adc a b c : m _) = adcW a b c := by
  simp [adc_def]
@[simp] theorem run_sbb (a b c : UInt32) : Run.run (Machine.sbb a b c : m _) = sbbW a b c := by
  simp [sbb_def]
@[simp] theorem run_xor (a b : UInt32) : Run.run (Machine.xor a b : m _) = a ^^^ b := by
  simp [xor_def]
@[simp] theorem run_or (a b : UInt32) : Run.run (Machine.or a b : m _) = a ||| b := by
  simp [or_def]
@[simp] theorem run_sel (k a b : UInt32) : Run.run (Machine.sel k a b : m _) = selW k a b := by
  simp [sel_def]
@[simp] theorem run_nz (x : UInt32) : Run.run (Machine.nz x : m _) = nzW x := by
  simp [nz_def]
@[simp] theorem run_bit (x : UInt32) (i : Nat) : Run.run (Machine.bit x i : m _) = bitW x i := by
  simp [bit_def]
@[simp] theorem run_byte (x : UInt32) (i : Nat) : Run.run (Machine.byte x i : m _) = byteW x i := by
  simp [byte_def]
@[simp] theorem run_pack (a b c d : UInt32) : Run.run (Machine.pack a b c d : m _) = packW a b c d := by
  simp [pack_def]
end RunOps

@[simp] theorem lit_u32 (x : UInt32) : (Word.lit x : UInt32) = x := rfl

/-! ## Events of each operation (in `Rec`) -/

@[simp] theorem evs_mac (a b c d : UInt32) : (Machine.mac a b c d : Rec _).evs = [.op "mac"] := rfl
@[simp] theorem evs_adc (a b c : UInt32) : (Machine.adc a b c : Rec _).evs = [.op "adc"] := rfl
@[simp] theorem evs_sbb (a b c : UInt32) : (Machine.sbb a b c : Rec _).evs = [.op "sbb"] := rfl
@[simp] theorem evs_xor (a b : UInt32) : (Machine.xor a b : Rec _).evs = [.op "xor"] := rfl
@[simp] theorem evs_or (a b : UInt32) : (Machine.or a b : Rec _).evs = [.op "or"] := rfl
@[simp] theorem evs_sel (k a b : UInt32) : (Machine.sel k a b : Rec _).evs = [.op "sel"] := rfl
@[simp] theorem evs_nz (x : UInt32) : (Machine.nz x : Rec _).evs = [.op "nz"] := rfl
@[simp] theorem evs_bit (x : UInt32) (i : Nat) : (Machine.bit x i : Rec _).evs = [.op "bit"] := rfl
@[simp] theorem evs_byte (x : UInt32) (i : Nat) : (Machine.byte x i : Rec _).evs = [.op "byte"] := rfl
@[simp] theorem evs_pack (a b c d : UInt32) : (Machine.pack a b c d : Rec _).evs = [.op "pack"] := rfl

/-! ## What the instructions compute (as natural numbers) -/

theorem u32_lt (x : UInt32) : x.toNat < (4294967296 : Nat) := x.toNat_lt

private theorem split64 (s : UInt64) (h : s.toNat < (4294967296 : Nat) * (4294967296 : Nat)) :
    s.toUInt32.toNat = s.toNat % (4294967296 : Nat) ∧ (s >>> 32).toUInt32.toNat = s.toNat / (4294967296 : Nat) := by
  refine ⟨UInt64.toNat_toUInt32 s, ?_⟩
  rw [UInt64.toNat_toUInt32, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  have : s.toNat / 2 ^ (32 % 64) < 2 ^ 32 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]; exact h
  exact Nat.mod_eq_of_lt this

theorem macW_spec (a b c d : UInt32) :
    (macW a b c d).1.toNat + (4294967296 : Nat) * (macW a b c d).2.toNat = a.toNat * b.toNat + c.toNat + d.toNat := by
  have ha := u32_lt a; have hb := u32_lt b; have hc := u32_lt c; have hd := u32_lt d
  have hab : a.toNat * b.toNat ≤ 4294967295 * 4294967295 := Nat.mul_le_mul (by omega) (by omega)
  have hs : (a.toUInt64 * b.toUInt64 + c.toUInt64 + d.toUInt64).toNat =
      a.toNat * b.toNat + c.toNat + d.toNat := by
    simp only [UInt64.toNat_add, UInt64.toNat_mul, UInt32.toNat_toUInt64]
    have e1 : a.toNat * b.toNat % 2 ^ 64 = a.toNat * b.toNat := Nat.mod_eq_of_lt (by omega)
    rw [e1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨h1, h2⟩ := split64 (a.toUInt64 * b.toUInt64 + c.toUInt64 + d.toUInt64) (by rw [hs]; omega)
  simp only [macW, h1, h2, hs]
  exact Nat.mod_add_div _ _

theorem adcW_spec (a b c : UInt32) :
    (adcW a b c).1.toNat + (4294967296 : Nat) * (adcW a b c).2.toNat = a.toNat + b.toNat + c.toNat := by
  have ha := u32_lt a; have hb := u32_lt b; have hc := u32_lt c
  have hs : (a.toUInt64 + b.toUInt64 + c.toUInt64).toNat = a.toNat + b.toNat + c.toNat := by
    simp only [UInt64.toNat_add, UInt32.toNat_toUInt64]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  obtain ⟨h1, h2⟩ := split64 (a.toUInt64 + b.toUInt64 + c.toUInt64) (by rw [hs]; omega)
  simp only [adcW, h1, h2, hs]
  exact Nat.mod_add_div _ _

theorem adcW_carry (a b c : UInt32) (hc : c.toNat ≤ 1) : (adcW a b c).2.toNat ≤ 1 := by
  have := adcW_spec a b c
  have ha := u32_lt a; have hb := u32_lt b
  have : (4294967296 : Nat) * (adcW a b c).2.toNat < (4294967296 : Nat) * 2 := by omega
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left this)

theorem sbbW_spec (a b c : UInt32) (hc : c.toNat ≤ 1) :
    (sbbW a b c).1.toNat + b.toNat + c.toNat = a.toNat + (4294967296 : Nat) * (sbbW a b c).2.toNat ∧
      (sbbW a b c).2.toNat ≤ 1 := by
  have ha := u32_lt a; have hb := u32_lt b
  have hx : (a.toUInt64 + 0x100000000).toNat = a.toNat + (4294967296 : Nat) := by
    simp only [UInt64.toNat_add, UInt32.toNat_toUInt64]
    exact Nat.mod_eq_of_lt (by have : (0x100000000 : UInt64).toNat = 4294967296 := rfl; omega)
  have hy : (b.toUInt64 + c.toUInt64).toNat = b.toNat + c.toNat := by
    simp only [UInt64.toNat_add, UInt32.toNat_toUInt64]
    exact Nat.mod_eq_of_lt (by omega)
  have hs : ((a.toUInt64 + 0x100000000) - (b.toUInt64 + c.toUInt64)).toNat =
      a.toNat + (4294967296 : Nat) - (b.toNat + c.toNat) := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hx, hy]; omega)), hx, hy]
  obtain ⟨h1, h2⟩ := split64 ((a.toUInt64 + 0x100000000) - (b.toUInt64 + c.toUInt64))
    (by rw [hs]; omega)
  generalize hS : a.toNat + (4294967296 : Nat) - (b.toNat + c.toNat) = S at hs
  have hq : S / (4294967296 : Nat) ≤ 1 := by rw [Nat.div_le_iff_le_mul_add_pred (by decide)]; omega
  have hsub : ((1 : UInt32) - ((((a.toUInt64 + (0x100000000 : UInt64)) -
      (b.toUInt64 + c.toUInt64)) >>> 32).toUInt32)).toNat = 1 - S / (4294967296 : Nat) := by
    rw [UInt32.toNat_sub, h2, hs]
    have : (1 : UInt32).toNat = 1 := rfl
    rw [this]; omega
  have hm := Nat.mod_add_div S (4294967296 : Nat)
  simp only [sbbW]
  rw [h1, hs, hsub]
  rcases Nat.lt_or_ge S (4294967296 : Nat) with hl | hl
  · rw [Nat.div_eq_of_lt hl, Nat.mod_eq_of_lt hl]; omega
  · have e1 : S / (4294967296 : Nat) = 1 := by
      have := Nat.div_le_div_right (c := (4294967296 : Nat)) hl
      rw [Nat.div_self (by decide)] at this; omega
    rw [e1] at hm ⊢; omega

theorem selW_ones (a b : UInt32) : selW 0xFFFFFFFF a b = a := by
  apply UInt32.toNat_inj.mp
  simp only [selW, UInt32.toNat_xor, UInt32.toNat_and]
  have e : (0xFFFFFFFF : UInt32).toNat = 2 ^ 32 - 1 := rfl
  rw [e, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt]
  · rw [← Nat.xor_assoc, Nat.xor_comm b.toNat, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
  · exact Nat.xor_lt_two_pow (u32_lt a) (u32_lt b)

theorem selW_zero (a b : UInt32) : selW 0 a b = b := by
  apply UInt32.toNat_inj.mp
  simp only [selW, UInt32.toNat_xor, UInt32.toNat_and, UInt32.toNat_zero, Nat.and_zero,
    Nat.xor_zero]

/-- A mask word: all ones for `true`, zero for `false`. -/
def maskOf (b : Bool) : UInt32 := if b then 0xFFFFFFFF else 0

@[simp] theorem selW_mask (b : Bool) (x y : UInt32) : selW (maskOf b) x y = if b then x else y := by
  cases b
  · exact selW_zero x y
  · exact selW_ones x y

theorem nzW_eq (x : UInt32) : nzW x = maskOf (x ≠ 0) := by
  have hx := u32_lt x
  have hs : (x.toUInt64 + 0xFFFFFFFF).toNat = x.toNat + ((4294967296 : Nat) - 1) := by
    simp only [UInt64.toNat_add, UInt32.toNat_toUInt64]
    exact Nat.mod_eq_of_lt (by have : (0xFFFFFFFF : UInt64).toNat = 2 ^ 32 - 1 := rfl; omega)
  obtain ⟨-, h2⟩ := split64 (x.toUInt64 + 0xFFFFFFFF) (by rw [hs]; omega)
  apply UInt32.toNat_inj.mp
  unfold nzW maskOf
  rw [UInt32.toNat_sub, h2, hs, UInt32.toNat_zero]
  by_cases h0 : x = 0
  · subst h0; simp
  · have : x.toNat ≠ 0 := fun h => h0 (UInt32.toNat_inj.mp (by rw [h]; rfl))
    have hq : (x.toNat + ((4294967296 : Nat) - 1)) / (4294967296 : Nat) = 1 := by
      rw [Nat.div_eq_iff (by decide)]; omega
    simp [h0, hq]

theorem bitW_eq (x : UInt32) (i : Nat) (hi : i < 32) : bitW x i = maskOf (x.toNat.testBit i) := by
  apply UInt32.toNat_inj.mp
  unfold bitW maskOf
  have hi' : (i.toUInt32).toNat = i := by
    rw [Nat.toUInt32_eq, UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
  have hb : ((x >>> i.toUInt32) &&& 1).toNat = (x.toNat >>> i) % 2 := by
    rw [UInt32.toNat_and, UInt32.toNat_shiftRight, hi', Nat.mod_eq_of_lt hi]
    exact Nat.and_one_is_mod _
  rw [UInt32.toNat_sub, hb, UInt32.toNat_zero, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (x.toNat >>> i) with h | h <;> simp [h]

theorem byteW_toNat (x : UInt32) (i : Nat) (hi : i < 4) :
    (byteW x i).toNat = x.toNat / 2 ^ (8 * i) % 256 := by
  unfold byteW
  have hi' : ((8 * i).toUInt32).toNat = 8 * i := by
    rw [Nat.toUInt32_eq, UInt32.toNat_ofNat_of_lt' (by unfold UInt32.size; omega)]
  rw [UInt32.toNat_and, UInt32.toNat_shiftRight, hi', Nat.mod_eq_of_lt (by omega),
    Nat.shiftRight_eq_div_pow]
  exact Nat.and_two_pow_sub_one_eq_mod _ 8

theorem packW_toNat (b0 b1 b2 b3 : UInt32) (h0 : b0.toNat < 256) (h1 : b1.toNat < 256)
    (h2 : b2.toNat < 256) (h3 : b3.toNat < 256) :
    (packW b0 b1 b2 b3).toNat = b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat := by
  unfold packW
  simp only [UInt32.toNat_add, UInt32.toNat_mul]
  have e1 : (0x100 : UInt32).toNat = 256 := rfl
  have e2 : (0x10000 : UInt32).toNat = 65536 := rfl
  have e3 : (0x1000000 : UInt32).toNat = 16777216 := rfl
  rw [e1, e2, e3]
  repeat rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-! Propositional copies of the `Rec` laws (proved by cases, not by `rfl`): `simp` rewrites
with them by proof, so the kernel never has to re-check a large unfolding definitionally. -/

theorem Rec.bind_evs' {α β : Type} (x : Rec α) (f : α → Rec β) :
    (x >>= f).evs = x.evs ++ (f x.val).evs := by cases x; exact rfl
theorem Rec.bind_val' {α β : Type} (x : Rec α) (f : α → Rec β) :
    (x >>= f).val = (f x.val).val := by cases x; exact rfl
theorem Rec.pure_evs' {α : Type} (a : α) : (pure a : Rec α).evs = [] := by simp
theorem Rec.pure_val' {α : Type} (a : α) : (pure a : Rec α).val = a := by simp

end LeanTLS.CT
