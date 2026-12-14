import LeanTLS.CT.Field
/-!
# Short Weierstrass curves on fixed-width digits (the code the binaries run on secrets)

Jacobian points `(X, Y, Z)` whose coordinates are field elements of `LeanTLS.CT.Field`
(Montgomery form), written over the word interface of `LeanTLS.CT.Machine`.

The formulas are those of `LeanTLS.EC.Curve.double` / `add` / `fixedStep` / `toAffine`, with
every case computed and the result **selected by masks**: the doubling's ∞ test (`Z = 0` or
`Y = 0`), the addition's ∞ tests and its equal-`x` tests (`U₁ = U₂`, then `S₁ = S₂`), and the
fixed step's "accumulator is ∞" test are `isZero` / `eqMask` masks fed to `selRow`, never
branches. The scalar's bits are read from its digits with `Machine.bit`, for a public number of
iterations (`c.bits`: 256 for P-256, 384 for P-384), leading zeros included.

`LeanTLS.CT.CurveProps` proves that each function computes exactly its `Nat` counterpart in
`LeanTLS.EC` (and through `LeanTLS.Curve.Props`, the SEC 1 group law), and that the events do
not depend on the scalar or the points.
-/
namespace LeanTLS.CT
open Leak

/-- A Jacobian point on digits. -/
abbrev JP (W : Type) := List W × List W × List W

section Code
variable {m : Type → Type} [Monad m] {W : Type} [Word W] [Machine m W]

/-- `P` if the mask is all ones, `Q` if it is zero, coordinate by coordinate. -/
def selP (k : W) (P Q : JP W) : m (JP W) := do
  let x ← selRow k P.1 Q.1
  let y ← selRow k P.2.1 Q.2.1
  let z ← selRow k P.2.2 Q.2.2
  pure (x, y, z)

/-- The point at infinity `(1, 1, 0)` (`EC.Curve.infinity`), in Montgomery form. -/
def infP (F : Field) : JP W := (fconst F 1, fconst F 1, fconst F 0)

/-- `EC.Curve.double` with the ∞ case selected by a mask. `a` is the curve coefficient. -/
def dblP (F : Field) (a : Nat) (P : JP W) : m (JP W) := do
  let zz0 ← fzero P.2.2
  let yz0 ← fzero P.2.1
  let inf ← Machine.or zz0 yz0
  let xx ← fmul F P.1 P.1
  let yy ← fmul F P.2.1 P.2.1
  let yyyy ← fmul F yy yy
  let zz ← fmul F P.2.2 P.2.2
  let t1 ← fmul F P.1 yy
  let s ← fmul F (fconst F 4) t1
  let t2 ← fmul F (fconst F 3) xx
  let t3 ← fmul F zz zz
  let t4 ← fmul F (fconst F a) t3
  let mm ← fadd F t2 t4
  let t5 ← fmul F mm mm
  let t6 ← fmul F (fconst F 2) s
  let x3 ← fsub F t5 t6
  let t7 ← fsub F s x3
  let t8 ← fmul F mm t7
  let t9 ← fmul F (fconst F 8) yyyy
  let y3 ← fsub F t8 t9
  let t10 ← fmul F P.2.1 P.2.2
  let z3 ← fmul F (fconst F 2) t10
  selP inf (infP F) (x3, y3, z3)

/-- `EC.Curve.add` with all four exceptional cases selected by masks. -/
def addP (F : Field) (a : Nat) (P Q : JP W) : m (JP W) := do
  let z1z1 ← fmul F P.2.2 P.2.2
  let z2z2 ← fmul F Q.2.2 Q.2.2
  let u1 ← fmul F P.1 z2z2
  let u2 ← fmul F Q.1 z1z1
  let t1 ← fmul F Q.2.2 z2z2
  let s1 ← fmul F P.2.1 t1
  let t2 ← fmul F P.2.2 z1z1
  let s2 ← fmul F Q.2.1 t2
  let h ← fsub F u2 u1
  let r ← fsub F s2 s1
  let hh ← fmul F h h
  let hhh ← fmul F h hh
  let rr ← fmul F r r
  let t3 ← fsub F rr hhh
  let u1hh ← fmul F u1 hh
  let t4 ← fmul F (fconst F 2) u1hh
  let x3 ← fsub F t3 t4
  let t5 ← fsub F u1hh x3
  let t6 ← fmul F r t5
  let t7 ← fmul F s1 hhh
  let y3 ← fsub F t6 t7
  let t8 ← fmul F P.2.2 Q.2.2
  let z3 ← fmul F h t8
  let d ← dblP F a P
  let mu ← feq u1 u2
  let ms ← feq s1 s2
  let r1 ← selP ms d (infP F)
  let r2 ← selP mu r1 (x3, y3, z3)
  let m2 ← fzero Q.2.2
  let r3 ← selP m2 P r2
  let m1 ← fzero P.2.2
  selP m1 Q r3

/-- `EC.Curve.fixedStep` for the bit mask `bm`. -/
def stepP (F : Field) (a : Nat) (pt acc : JP W) (bm : W) : m (JP W) := do
  let inf ← fzero acc.2.2
  let x ← selP inf pt acc
  let dx ← dblP F a x
  let sx ← addP F a dx pt
  let q1 ← selP bm pt (infP F)
  let q2 ← selP bm sx dx
  selP inf q1 q2

/-- Bit `t` of the scalar digits `kd` as a mask (0 beyond the digits). -/
def digitBit (kd : List W) (t : Nat) : m W :=
  Machine.bit (kd.getD (t / 32) (Word.lit 0)) (t % 32)

def smulLoop (F : Field) (a : Nat) (kd : List W) (pt : JP W) : List Nat → JP W → m (JP W)
  | [], acc => pure acc
  | t :: ts, acc => do
    let b ← digitBit kd t
    let acc ← stepP F a pt acc b
    smulLoop F a kd pt ts acc

/-- `k · P` over the bits `nb − 1 … 0` of the scalar digits (`EC.Curve.smulFixed` for
`nb = c.bits`). -/
def smulP (F : Field) (a nb : Nat) (kd : List W) (pt : JP W) : m (JP W) :=
  smulLoop F a kd pt (List.range nb).reverse (infP F)

/-- `EC.Curve.toAffine` without its branch: the mask "`Z = 0`" and the plain digits of
`X·Z⁻²`, `Y·Z⁻³` (`Z⁻¹ = Z^(p−2)`, public exponent). -/
def affP (F : Field) (P : JP W) : m (W × List W × List W) := do
  let zm ← fzero P.2.2
  let zi ← fpow F P.2.2 (F.p - 2)
  let zi2 ← fmul F zi zi
  let x ← fmul F P.1 zi2
  let zi3 ← fmul F zi2 zi
  let y ← fmul F P.2.1 zi3
  let x ← toPlain F x
  let y ← toPlain F y
  pure (zm, x, y)

/-- A plain point (public coordinates, e.g. a base point or a validated peer key) entered into
Montgomery form, `Z = 1`. -/
def ofAffP (F : Field) (x y : List W) : m (JP W) := do
  let x ← ofPlain F x
  let y ← ofPlain F y
  pure (x, y, fconst F 1)

end Code

end LeanTLS.CT
