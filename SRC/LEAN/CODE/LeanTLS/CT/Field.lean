import LeanTLS.CT.Digits
import LeanTLS.RSA
/-!
# Prime-field arithmetic on fixed-width digits (Montgomery form)

A `Field` is an odd modulus `p` of `n` 32-bit digits with its Montgomery constant
`m' = −p⁻¹ mod 2³²`. A field element is an `n`-digit list `A` with `val A < p`; it stands for
`φ A = val A · R⁻¹ mod p` (`R = 2^(32n)`; `R⁻¹ = ((p+1)/2)^(32n)` since `2·(p+1)/2 ≡ 1`).

Proved for every field with `Ok` (odd, `2 < p < R`, `p·m' ≡ −1 mod 2³²`), in every monad with
`Run`:
* `fmul_spec`, `fadd_spec`, `fsub_spec`: `φ` of the result is `φ A · φ B mod p`,
  `(φ A + φ B) mod p`, `(φ A + p − φ B mod p) mod p`, and the result is again a field element;
* `fconst_spec`: the constant `fconst F x` stands for `x mod p`;
* `fpow_spec`: `fpow F A e` (square-and-multiply over the bits of a **public** exponent `e`;
  inversion is `fpow F A (p − 2)`) stands for `(φ A)^e mod p`;
* `ofPlain_spec`, `toPlain_spec`: conversion from and to the plain value;
* `feq_spec`, `fzero_spec`: masks for equality and zero.

`Ok` holds for the P-256, P-384 and Curve25519 field primes and the P-256 and P-384 group
orders (`*_ok`, by kernel computation).
-/
namespace LeanTLS.CT
open Leak

/-- The `n` low digits of `x` (public values only: `Nat` arithmetic). -/
def digitsOf : Nat → Nat → List UInt32
  | 0, _ => []
  | n + 1, x => (x % (4294967296 : Nat)).toUInt32 :: digitsOf n (x / (4294967296 : Nat))

theorem digitsOf_len : ∀ n x, (digitsOf n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [digitsOf, digitsOf_len n]

theorem val_digitsOf : ∀ n x, val (digitsOf n x) = x % (4294967296 : Nat) ^ n
  | 0, x => by simp [digitsOf, Nat.mod_one]
  | n + 1, x => by
    simp only [digitsOf, val_cons, val_digitsOf n]
    have : ((x % (4294967296 : Nat)).toUInt32).toNat = x % (4294967296 : Nat) := by
      rw [Nat.toUInt32_eq, UInt32.toNat_ofNat_of_lt' (Nat.mod_lt _ (by decide))]
    rw [this, Nat.pow_succ, Nat.mul_comm ((4294967296 : Nat) ^ n), Nat.mod_mul]

/-- `−p⁻¹ mod 2³²` by Newton's iteration (public `p`; checked by `Field.Ok`). -/
def negInv32 (p : Nat) : Nat :=
  let step := fun (x : Nat) => x * (2 + (4294967296 : Nat) - p * x % (4294967296 : Nat)) % (4294967296 : Nat)
  ((4294967296 : Nat) - step (step (step (step (step 1))))) % (4294967296 : Nat)

/-- An odd modulus with its digit count and Montgomery constant. -/
structure Field where
  p : Nat
  n : Nat
  m' : UInt32
  deriving Repr

namespace Field

/-- The field of an odd modulus: as many digits as `p` needs. -/
def ofModulus (p : Nat) : Field := ⟨p, Nat.log2 p / 32 + 1, (negInv32 p).toUInt32⟩

def R (F : Field) : Nat := (4294967296 : Nat) ^ F.n
def rinv (F : Field) : Nat := ((F.p + 1) / 2) ^ (32 * F.n) % F.p

structure Ok (F : Field) : Prop where
  odd : F.p % 2 = 1
  big : 2 < F.p
  fits : F.p < (4294967296 : Nat) ^ F.n
  inv : (F.p * F.m'.toNat + 1) % (4294967296 : Nat) = 0

/-- The checks of `Ok`, as a `Bool` (run on public moduli). -/
def okB (F : Field) : Bool :=
  F.p % 2 == 1 && 2 < F.p && F.p < (4294967296 : Nat) ^ F.n && (F.p * F.m'.toNat + 1) % (4294967296 : Nat) == 0

theorem okB_ok (F : Field) (h : F.okB = true) : F.Ok := by
  simp only [okB, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

/-- The digits of `p`. -/
def pd (F : Field) : List UInt32 := digitsOf F.n F.p
/-- The Montgomery form of a public `x`. -/
def mont (F : Field) (x : Nat) : List UInt32 := digitsOf F.n (x * F.R % F.p)
/-- The digits of `R² mod p` (to enter Montgomery form). -/
def r2 (F : Field) : List UInt32 := digitsOf F.n (F.R * F.R % F.p)
/-- The digits of 1 (to leave Montgomery form). -/
def one (F : Field) : List UInt32 := digitsOf F.n 1

/-- The value a field element stands for. -/
def φ (F : Field) (A : List UInt32) : Nat := val A * F.rinv % F.p

/-- A field element: `n` digits, reduced. -/
def WF (F : Field) (A : List UInt32) : Prop := A.length = F.n ∧ val A < F.p

end Field

open Field

/-! ## The code (generic in the word type) -/

section Code
variable {m : Type → Type} [Monad m] {W : Type} [Word W] [Machine m W]

def litRow (l : List UInt32) : List W := l.map Word.lit

def fadd (F : Field) (a b : List W) : m (List W) := modAdd (litRow F.pd) a b
def fsub (F : Field) (a b : List W) : m (List W) := modSub (litRow F.pd) a b
def fmul (F : Field) (a b : List W) : m (List W) := montMul (litRow F.pd) (Word.lit F.m') a b
def fconst (F : Field) (x : Nat) : List W := litRow (F.mont x)
/-- Enter Montgomery form: `A·R² / R`. -/
def ofPlain (F : Field) (a : List W) : m (List W) := fmul F a (litRow F.r2)
/-- Leave Montgomery form: `A·1 / R`. -/
def toPlain (F : Field) (a : List W) : m (List W) := fmul F a (litRow F.one)
def feq (a b : List W) : m W := eqMask a b
def fzero (a : List W) : m W := isZero a

/-- Square and multiply over public bits (most significant first). -/
def powBits (F : Field) (a : List W) : List Bool → List W → m (List W)
  | [], r => pure r
  | b :: bs, r => do
    let r ← fmul F r r
    let r ← if b then fmul F r a else pure r
    powBits F a bs r

/-- The bits of a public exponent, most significant first. -/
def expBits (e : Nat) : List Bool := (List.range (Nat.log2 e + 1)).reverse.map e.testBit

/-- `a^e` for a **public** exponent `e`: the branch is on the bits of `e`, never on `a`. -/
def fpow (F : Field) (a : List W) (e : Nat) : m (List W) := powBits F a (expBits e) (fconst F 1)

/-- Little-endian bytes (one per word, `< 256`) to digits, four bytes per digit. -/
def packLE : List W → m (List W)
  | b0 :: b1 :: b2 :: b3 :: rest => do
    let x ← Machine.pack b0 b1 b2 b3
    let r ← packLE rest
    pure (x :: r)
  | _ => pure []

/-- Digits to little-endian bytes (one per word). -/
def unpackLE : List W → m (List W)
  | [] => pure []
  | x :: xs => do
    let b0 ← Machine.byte x 0
    let b1 ← Machine.byte x 1
    let b2 ← Machine.byte x 2
    let b3 ← Machine.byte x 3
    let r ← unpackLE xs
    pure (b0 :: b1 :: b2 :: b3 :: r)

end Code

@[simp] theorem litRow_u32 (l : List UInt32) : (litRow l : List UInt32) = l :=
  List.map_id l

/-! ## Residues -/

section Residues
variable {p : Nat} [NeZero p]

theorem fofNat_mul (x y : Nat) : Fin.ofNat p (x * y % p) = Fin.ofNat p x * Fin.ofNat p y := by
  apply Fin.ext; simp [Fin.val_mul, Nat.mul_mod]

theorem fofNat_mul' (x y : Nat) : Fin.ofNat p (x * y) = Fin.ofNat p x * Fin.ofNat p y := by
  apply Fin.ext; simp [Fin.val_mul, Nat.mul_mod]

theorem fofNat_add (x y : Nat) : Fin.ofNat p ((x + y) % p) = Fin.ofNat p x + Fin.ofNat p y := by
  apply Fin.ext; simp [Fin.val_add, Nat.add_mod]

theorem fofNat_mod (x : Nat) : Fin.ofNat p (x % p) = Fin.ofNat p x := by
  apply Fin.ext; simp

theorem fofNat_sub (x y : Nat) :
    Fin.ofNat p ((x + p - y % p) % p) = Fin.ofNat p x - Fin.ofNat p y := by
  apply Fin.ext
  have hp : 0 < p := Nat.pos_of_neZero p
  have hy : y % p < p := Nat.mod_lt _ hp
  simp only [Fin.val_ofNat, Fin.val_sub, Nat.mod_mod]
  have : x + p - y % p = x + (p - y % p) := by omega
  rw [this, Nat.add_comm (p - y % p), ← Nat.mod_add_mod x, Nat.add_comm]

theorem fofNat_pow (x e : Nat) : Fin.ofNat p (x ^ e % p) = Fin.ofNat p x ^ e := by
  apply Fin.ext; simp [Fin.val_pow, ← Nat.pow_mod]

theorem fofNat_inj {x y : Nat} (hx : x < p) (hy : y < p) : Fin.ofNat p x = Fin.ofNat p y ↔ x = y := by
  constructor
  · intro h; have := congrArg Fin.val h
    simp only [Fin.val_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this; exact this
  · rintro rfl; rfl

end Residues

/-! ## The field facts -/

namespace Field
variable (F : Field) (hF : F.Ok)
include hF

theorem neZero : NeZero F.p := ⟨by have := hF.big; omega⟩

theorem R_rinv : F.R * F.rinv % F.p = 1 := by
  have hodd := hF.odd; have hbig := hF.big
  have h2 : 2 * ((F.p + 1) / 2) % F.p = 1 := by
    rw [show 2 * ((F.p + 1) / 2) = 1 + F.p by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  unfold R rinv
  rw [Nat.mul_mod_mod, show (4294967296 : Nat) = 2 ^ 32 from rfl, ← Nat.pow_mul, ← Nat.mul_pow, Nat.pow_mod, h2,
    Nat.one_pow, Nat.mod_eq_of_lt (by omega)]

theorem val_pd : val F.pd = F.p := by
  rw [pd, val_digitsOf, Nat.mod_eq_of_lt hF.fits]

omit hF in
theorem pd_len : F.pd.length = F.n := digitsOf_len _ _

theorem montOk : MontOk F.pd F.m' := ⟨by rw [val_pd F hF]; exact hF.odd,
  by rw [val_pd F hF]; have := hF.big; omega, by rw [val_pd F hF]; exact hF.inv⟩

theorem φ_lt (A : List UInt32) : F.φ A < F.p := Nat.mod_lt _ (by have := hF.big; omega)

/-- `φ` in `Fin p`. -/
theorem φ_fin (A : List UInt32) :
    haveI := neZero F hF
    Fin.ofNat F.p (F.φ A) = Fin.ofNat F.p (val A) * Fin.ofNat F.p F.rinv := by
  haveI := neZero F hF
  exact fofNat_mul _ _

theorem Rr_fin : haveI := neZero F hF
    Fin.ofNat F.p F.R * Fin.ofNat F.p F.rinv = 1 := by
  haveI := neZero F hF
  rw [← fofNat_mul, R_rinv F hF]; rfl

theorem val_eq_of_φ (A : List UInt32) (hA : F.WF A) : val A = F.φ A * F.R % F.p := by
  haveI := neZero F hF
  have h1 : F.φ A * F.R % F.p < F.p := Nat.mod_lt _ (Nat.pos_of_neZero _)
  apply (fofNat_inj hA.2 h1).mp
  rw [fofNat_mul, φ_fin F hF]
  have := Rr_fin F hF
  grind

theorem φ_inj (A C : List UInt32) (hA : F.WF A) (hC : F.WF C) : F.φ A = F.φ C ↔ A = C := by
  constructor
  · intro h
    apply val_inj _ _ (by rw [hA.1, hC.1])
    rw [val_eq_of_φ F hF A hA, val_eq_of_φ F hF C hC, h]
  · rintro rfl; rfl

theorem φ_zero (A : List UInt32) (hA : F.WF A) : F.φ A = 0 ↔ val A = 0 := by
  constructor
  · intro h; rw [val_eq_of_φ F hF A hA, h]; simp
  · intro h; simp [φ, h]

end Field

section Specs
variable {m : Type → Type} [Monad m] [Tick m] [Run m] (F : Field) (hF : F.Ok)
include hF

theorem fmul_spec (A C : List UInt32) (hA : F.WF A) (hC : F.WF C) :
    F.WF (Run.run (fmul F A C : m _)) ∧
    F.φ (Run.run (fmul F A C : m _)) = F.φ A * F.φ C % F.p := by
  haveI := Field.neZero F hF
  have hp := Field.val_pd F hF
  obtain ⟨hl, hlt, hm⟩ := montMul_spec (m := m) F.pd F.m' (Field.montOk F hF) A C
    (by rw [hA.1, Field.pd_len]) (by rw [hC.1, Field.pd_len]) (by rw [hp]; exact hA.2)
    (by rw [hp]; exact hC.2)
  simp only [fmul, litRow_u32, lit_u32]
  rw [hp, Field.pd_len] at *
  refine ⟨⟨hl, hlt⟩, ?_⟩
  generalize Run.run (montMul F.pd F.m' A C : m _) = r at hl hlt hm
  apply (fofNat_inj (Field.φ_lt F hF r) (Nat.mod_lt _ (Nat.pos_of_neZero _))).mp
  have hm' := congrArg (Fin.ofNat F.p) hm
  rw [fofNat_mul, fofNat_mul, ← Field.R] at hm'
  rw [fofNat_mul, Field.φ_fin F hF, Field.φ_fin F hF, Field.φ_fin F hF]
  have := Field.Rr_fin F hF
  grind

theorem fadd_spec (A C : List UInt32) (hA : F.WF A) (hC : F.WF C) :
    F.WF (Run.run (fadd F A C : m _)) ∧
    F.φ (Run.run (fadd F A C : m _)) = (F.φ A + F.φ C) % F.p := by
  haveI := Field.neZero F hF
  have hp := Field.val_pd F hF
  obtain ⟨hl, hv⟩ := modAdd_spec (m := m) F.pd A C (by rw [hA.1, Field.pd_len])
    (by rw [hC.1, Field.pd_len]) (by rw [hp]; exact hA.2) (by rw [hp]; exact hC.2)
  simp only [fadd, litRow_u32]
  rw [hp, Field.pd_len] at *
  refine ⟨⟨hl, by rw [hv]; exact Nat.mod_lt _ (Nat.pos_of_neZero _)⟩, ?_⟩
  apply (fofNat_inj (Field.φ_lt F hF _) (Nat.mod_lt _ (Nat.pos_of_neZero _))).mp
  rw [Field.φ_fin F hF, hv, fofNat_add, fofNat_add, Field.φ_fin F hF, Field.φ_fin F hF]
  grind

theorem fsub_spec (A C : List UInt32) (hA : F.WF A) (hC : F.WF C) :
    F.WF (Run.run (fsub F A C : m _)) ∧
    F.φ (Run.run (fsub F A C : m _)) = (F.φ A + F.p - F.φ C % F.p) % F.p := by
  haveI := Field.neZero F hF
  have hp := Field.val_pd F hF
  obtain ⟨hl, hv⟩ := modSub_spec (m := m) F.pd A C (by rw [hA.1, Field.pd_len])
    (by rw [hC.1, Field.pd_len]) (by rw [hp]; exact hA.2) (by rw [hp]; exact hC.2)
  simp only [fsub, litRow_u32]
  rw [hp, Field.pd_len] at *
  refine ⟨⟨hl, by rw [hv]; exact Nat.mod_lt _ (Nat.pos_of_neZero _)⟩, ?_⟩
  apply (fofNat_inj (Field.φ_lt F hF _) (Nat.mod_lt _ (Nat.pos_of_neZero _))).mp
  have hC' : val C = val C % F.p := (Nat.mod_eq_of_lt hC.2).symm
  rw [Field.φ_fin F hF, hv, hC', fofNat_sub, fofNat_sub, Field.φ_fin F hF, Field.φ_fin F hF]
  grind

theorem fconst_spec (x : Nat) : F.WF (fconst F x : List UInt32) ∧ F.φ (fconst F x : List UInt32) = x % F.p := by
  haveI := Field.neZero F hF
  have hlt : x * F.R % F.p < (4294967296 : Nat) ^ F.n := Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_neZero _)) hF.fits
  have hv : val (fconst F x : List UInt32) = x * F.R % F.p := by
    simp only [fconst, litRow_u32, Field.mont, val_digitsOf, Nat.mod_eq_of_lt hlt]
  refine ⟨⟨by simp [fconst, Field.mont, digitsOf_len], by rw [hv]; exact Nat.mod_lt _ (Nat.pos_of_neZero _)⟩, ?_⟩
  apply (fofNat_inj (Field.φ_lt F hF _) (Nat.mod_lt _ (Nat.pos_of_neZero _))).mp
  rw [Field.φ_fin F hF, hv, fofNat_mod, fofNat_mod, fofNat_mul']
  have := Field.Rr_fin F hF
  grind

theorem ofPlain_spec (A : List UInt32) (hA : F.WF A) :
    F.WF (Run.run (ofPlain F A : m _)) ∧ F.φ (Run.run (ofPlain F A : m _)) = val A := by
  haveI := Field.neZero F hF
  have hr2 : F.WF F.r2 := by
    have hlt : F.R * F.R % F.p < (4294967296 : Nat) ^ F.n := Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_neZero _)) hF.fits
    refine ⟨digitsOf_len _ _, ?_⟩
    rw [Field.r2, val_digitsOf, Nat.mod_eq_of_lt hlt]; exact Nat.mod_lt _ (Nat.pos_of_neZero _)
  have h := fmul_spec (m := m) F hF A F.r2 hA hr2
  simp only [ofPlain, litRow_u32]
  refine ⟨h.1, ?_⟩
  rw [h.2]
  apply (fofNat_inj (Nat.mod_lt _ (Nat.pos_of_neZero _)) hA.2).mp
  have hv : val F.r2 = F.R * F.R % F.p := by
    have hlt : F.R * F.R % F.p < (4294967296 : Nat) ^ F.n := Nat.lt_trans (Nat.mod_lt _ (Nat.pos_of_neZero _)) hF.fits
    rw [Field.r2, val_digitsOf, Nat.mod_eq_of_lt hlt]
  rw [fofNat_mul, Field.φ_fin F hF, Field.φ_fin F hF, hv, fofNat_mod, fofNat_mul']
  have := Field.Rr_fin F hF
  grind

/-- Leaving Montgomery form gives the plain value `φ A` itself. -/
theorem toPlain_spec (A : List UInt32) (hA : F.WF A) :
    (Run.run (toPlain F A : m _)).length = F.n ∧ val (Run.run (toPlain F A : m _)) = F.φ A := by
  haveI := Field.neZero F hF
  have hone : F.WF F.one := by
    refine ⟨digitsOf_len _ _, ?_⟩
    rw [Field.one, val_digitsOf, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by have := hF.big; omega) (Nat.le_of_lt hF.fits))]
    have := hF.big; omega
  have hv1 : val F.one = 1 := by
    rw [Field.one, val_digitsOf, Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (by have := hF.big; omega) (Nat.le_of_lt hF.fits))]
  have h := fmul_spec (m := m) F hF A F.one hA hone
  simp only [toPlain, litRow_u32]
  refine ⟨h.1.1, ?_⟩
  rw [Field.val_eq_of_φ F hF _ h.1, h.2]
  apply (fofNat_inj (Nat.mod_lt _ (Nat.pos_of_neZero _)) (Field.φ_lt F hF _)).mp
  rw [fofNat_mul, fofNat_mul, Field.φ_fin F hF F.one, hv1]
  have := Field.Rr_fin F hF
  grind

omit hF in
theorem fsel_spec (β : Bool) (A C : List UInt32) (h : A.length = C.length) :
    Run.run (selRow (maskOf β) A C : m _) = if β then A else C := selRow_spec β A C h

theorem feq_spec (A C : List UInt32) (hA : F.WF A) (hC : F.WF C) :
    Run.run (feq A C : m _) = maskOf (F.φ A = F.φ C) := by
  rw [feq, eqMask_spec _ _ (by rw [hA.1, hC.1])]
  congr 1
  simp [Field.φ_inj F hF A C hA hC]

theorem fzero_spec (A : List UInt32) (hA : F.WF A) :
    Run.run (fzero A : m _) = maskOf (F.φ A = 0) := by
  rw [fzero, isZero_spec]
  congr 1
  simp [Field.φ_zero F hF A hA]

theorem powBits_spec (A : List UInt32) (hA : F.WF A) (e : Nat) : ∀ (j : Nat) (r : List UInt32),
    F.WF r → F.φ r = F.φ A ^ (e / 2 ^ j) % F.p →
    F.WF (Run.run (powBits F A ((List.range j).reverse.map e.testBit) r : m _)) ∧
    F.φ (Run.run (powBits F A ((List.range j).reverse.map e.testBit) r : m _)) = F.φ A ^ e % F.p
  | 0, r, hr, hφ => by
    simp only [Nat.pow_zero, Nat.div_one] at hφ
    simpa [powBits] using ⟨hr, hφ⟩
  | j + 1, r, hr, hφ => by
    rw [List.range_succ, List.reverse_append]
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.map_cons, powBits, Run.run_bind]
    have hsq := fmul_spec (m := m) F hF r r hr hr
    have hst := RSA.powMod_step (F.φ A) e F.p j
    split
    · rename_i hb
      have hmu := fmul_spec (m := m) F hF _ A hsq.1 hA
      simp only [Run.run_bind]
      apply powBits_spec A hA e j _ hmu.1
      rw [hmu.2, hsq.2, hφ, ← hst, hb]; simp
    · rename_i hb
      simp only [Run.run_bind, Run.run_pure]
      apply powBits_spec A hA e j _ hsq.1
      rw [hsq.2, hφ, ← hst]; simp [hb]

/-- **Exponentiation by a public exponent** (inversion is `e = p − 2`). -/
theorem fpow_spec (A : List UInt32) (hA : F.WF A) (e : Nat) :
    F.WF (Run.run (fpow F A e : m _)) ∧ F.φ (Run.run (fpow F A e : m _)) = F.φ A ^ e % F.p := by
  have h1 := fconst_spec F hF 1
  apply powBits_spec (m := m) F hF A hA e (Nat.log2 e + 1) _ h1.1
  rw [h1.2, Nat.div_eq_of_lt Nat.lt_log2_self, Nat.pow_zero]

end Specs

/-! ## Bytes -/

/-- Base-256 little-endian value of a list of byte words. -/
def leVal : List UInt32 → Nat
  | [] => 0
  | x :: xs => x.toNat + 256 * leVal xs

def Bytes (l : List UInt32) : Prop := ∀ x ∈ l, x.toNat < 256

section BytesSpec
variable {m : Type → Type} [Monad m] [Tick m] [Run m]

theorem packLE_spec : ∀ (k : Nat) (l : List UInt32), l.length = 4 * k → Bytes l →
    (Run.run (packLE l : m _)).length = k ∧ val (Run.run (packLE l : m _)) = leVal l
  | 0, [], _, _ => by simp [packLE, leVal]
  | k + 1, b0 :: b1 :: b2 :: b3 :: rest, hl, hb => by
    simp only [Bytes, List.mem_cons, forall_eq_or_imp] at hb
    obtain ⟨h0, h1, h2, h3, hr⟩ := hb
    have ih := packLE_spec k rest (by simp at hl; omega) hr
    simp only [packLE, Run.run_bind, Run.run_pure, run_pack, List.length_cons, val_cons, leVal]
    refine ⟨by rw [ih.1], ?_⟩
    rw [ih.2, packW_toNat _ _ _ _ h0 h1 h2 h3]
    omega
  | 0, _ :: _, hl, _ => by simp only [List.length_cons, List.length_nil] at hl; omega
  | k + 1, [], hl, _ => by simp only [List.length_cons, List.length_nil] at hl; omega
  | k + 1, [_], hl, _ => by simp only [List.length_cons, List.length_nil] at hl; omega
  | k + 1, [_, _], hl, _ => by simp only [List.length_cons, List.length_nil] at hl; omega
  | k + 1, [_, _, _], hl, _ => by simp only [List.length_cons, List.length_nil] at hl; omega

theorem unpackLE_spec : ∀ (A : List UInt32),
    (Run.run (unpackLE A : m _)).length = 4 * A.length ∧ Bytes (Run.run (unpackLE A : m _)) ∧
    leVal (Run.run (unpackLE A : m _)) = val A
  | [] => by simp [unpackLE, Bytes, leVal]
  | x :: xs => by
    obtain ⟨ih1, ih2, ih3⟩ := unpackLE_spec xs
    simp only [unpackLE, Run.run_bind, Run.run_pure, run_byte, List.length_cons, leVal, val_cons]
    have hx := u32_lt x
    refine ⟨by rw [ih1]; omega, ?_, ?_⟩
    · intro y hy
      simp only [List.mem_cons] at hy
      rcases hy with rfl | rfl | rfl | rfl | hy
      all_goals first
        | exact ih2 y hy
        | (rw [byteW_toNat _ _ (by decide)]; exact Nat.mod_lt _ (by decide))
    · rw [ih3, byteW_toNat _ _ (by decide), byteW_toNat _ _ (by decide),
        byteW_toNat _ _ (by decide), byteW_toNat _ _ (by decide)]
      simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      omega

end BytesSpec

/-! ## Events -/

theorem montMul_len {m : Type → Type} [Monad m] [Tick m] [Run m] (p : List UInt32) (m' : UInt32)
    (a b : List UInt32) : (Run.run (montMul p m' a b : m _)).length = p.length := by
  simp only [montMul, Run.run_bind, Run.run_pure, lit_u32]
  rw [List.length_take, condSub_len, List.length_take,
    montLoop_len _ _ _ _ _ (by simp)]
  simp only [List.length_replicate]; omega

theorem fmul_len {m : Type → Type} [Monad m] [Tick m] [Run m] (F : Field) (a b : List UInt32) :
    (Run.run (fmul F a b : m _)).length = F.n := by
  simp [fmul, montMul_len, Field.pd, digitsOf_len]

theorem fmul_evs (F : Field) (a b : List UInt32) :
    (fmul F a b : Rec _).evs = montMulEvs F.n a.length := by
  simp [fmul, montMul_evs, Field.pd, digitsOf_len, litRow]

/-- The events of `powBits` depend only on the public bits. -/
theorem powBits_evs (F : Field) (a : List UInt32) : ∀ (bs : List Bool) (r : List UInt32),
    r.length = F.n →
    (powBits F a bs r : Rec _).evs =
      (bs.map fun b => montMulEvs F.n F.n ++ if b then montMulEvs F.n F.n else []).flatten
  | [], _, _ => rfl
  | b :: bs, r, hr => by
    have h1 := fmul_len (m := Rec) F r r
    simp only [run_rec] at h1
    cases b
    · simp only [powBits, Rec.bind_evs, fmul_evs, hr, Bool.false_eq_true, ↓reduceIte,
        Rec.pure_evs, List.map_cons, List.flatten_cons, List.append_nil, Rec.pure_val]
      rw [powBits_evs F a bs _ h1, List.nil_append]
    · have h2 := fmul_len (m := Rec) F (fmul F r r : Rec _).val a
      simp only [run_rec] at h2
      simp only [powBits, Rec.bind_evs, fmul_evs, hr, ↓reduceIte, List.map_cons,
        List.flatten_cons, h1, List.append_assoc]
      rw [powBits_evs F a bs _ h2]

theorem fpow_evs (F : Field) (a : List UInt32) (e : Nat) :
    (fpow F a e : Rec _).evs =
      ((expBits e).map fun b => montMulEvs F.n F.n ++ if b then montMulEvs F.n F.n else []).flatten := by
  unfold fpow
  exact powBits_evs F a _ _ (by simp [fconst, Field.mont, digitsOf_len])

/-! ## Lengths and events of the field operations -/

theorem fconst_len (F : Field) (x : Nat) : (fconst F x : List UInt32).length = F.n := by
  simp [fconst, litRow, Field.mont, digitsOf_len]

theorem litpd_len (F : Field) : (litRow F.pd : List UInt32).length = F.n := by
  simp [litRow, Field.pd, digitsOf_len]

theorem fadd_len {m : Type → Type} [Monad m] [Tick m] [Run m] (F : Field) (a b : List UInt32)
    (h : a.length = F.n) : (Run.run (fadd F a b : m _)).length = F.n := by
  simp only [fadd, modAdd, Run.run_bind, Run.run_pure, List.length_take, condSub_len,
    List.length_append, addRow_len, litpd_len, h, List.length_singleton]
  omega

theorem fsub_len {m : Type → Type} [Monad m] [Tick m] [Run m] (F : Field) (a b : List UInt32) :
    (Run.run (fsub F a b : m _)).length = a.length := by
  simp only [fsub, modSub, Run.run_bind, Run.run_pure, addRow_len, subRow_len]

theorem fadd_evs (F : Field) (a b : List UInt32) : (fadd F a b : Rec _).evs = modAddEvs a.length :=
  modAdd_evs _ _ _

theorem fsub_evs (F : Field) (a b : List UInt32) :
    (fsub F a b : Rec _).evs = List.replicate a.length (.op "sbb") ++ [.op "sbb"] ++
      List.replicate F.n (.op "sel") ++ List.replicate a.length (.op "adc") := by
  simp only [fsub, modSub, Rec.bind_evs, subRow_evs, negMask_evs, selRow_evs, addRow_evs,
    Rec.pure_evs, List.append_nil, List.append_assoc, litpd_len]
  have := subRow_len (m := Rec) a (b := b) 0
  simp only [run_rec] at this
  simp [this]

theorem unpackLE_evs : ∀ (A : List UInt32),
    (unpackLE A : Rec _).evs = List.replicate (4 * A.length) (.op "byte")
  | [] => rfl
  | x :: xs => by
    rw [List.length_cons, show 4 * (xs.length + 1) = 4 * xs.length + 1 + 1 + 1 + 1 by omega]
    simp [unpackLE, unpackLE_evs xs, List.replicate_succ]

end LeanTLS.CT
