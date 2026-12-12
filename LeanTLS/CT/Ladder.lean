import LeanTLS.CT.Field
/-!
# X25519 on fixed-width digits (the code the binaries run)

The RFC 7748 §5 ladder over the Curve25519 field `F25519` (`p = 2²⁵⁵ − 19`, eight 32-bit
digits, Montgomery form), written over the word interface of `LeanTLS.CT.Machine`:

* the scalar's bits are read from its 32 bytes with `Machine.bit`; clamping fixes bits 0–2, 254
  and 255, which are public positions, so those bits are constants;
* every one of the 255 steps performs the same operations: the masked conditional swaps
  (`cswap`, two `selRow`s each) and the fixed field formulas;
* `z⁻¹` is `z^(p−2)` with the public exponent's bits;
* the result leaves Montgomery form and is cut into bytes with `Machine.byte`.

`LeanTLS.CT.LadderProps` proves that this computes exactly the `Nat` ladder of
`LeanTLS.X25519` (`X25519.x25519_eq_ref`) and that its events are the same for every scalar and
u-coordinate.
-/
namespace LeanTLS.CT
open Leak

/-- The Curve25519 field: `p = 2²⁵⁵ − 19`, 8 digits. -/
def F25519 : Field := ⟨2 ^ 255 - 19, 8, (negInv32 (2 ^ 255 - 19)).toUInt32⟩

/-- Ladder state `(x₂, z₂, x₃, z₃, swap)` (RFC 7748 §5); `swap` is a mask. -/
structure LSt (W : Type) where
  x2 : List W
  z2 : List W
  x3 : List W
  z3 : List W
  sw : W

section Code
variable {m : Type → Type} [Monad m] {W : Type} [Word W] [Machine m W]

/-- Conditional swap by a mask: `(b, a)` if the mask is all ones, `(a, b)` if it is zero. -/
def cswapRow (k : W) (a b : List W) : m (List W × List W) := do
  let a' ← selRow k b a
  let b' ← selRow k a b
  pure (a', b')

/-- One ladder step for the scalar-bit mask `kt` (RFC 7748 §5). -/
def lstep (x1 : List W) (st : LSt W) (kt : W) : m (LSt W) := do
  let s ← Machine.xor st.sw kt
  let p1 ← cswapRow s st.x2 st.x3
  let p2 ← cswapRow s st.z2 st.z3
  let A ← fadd F25519 p1.1 p2.1
  let AA ← fmul F25519 A A
  let Bm ← fsub F25519 p1.1 p2.1
  let BB ← fmul F25519 Bm Bm
  let E ← fsub F25519 AA BB
  let C ← fadd F25519 p1.2 p2.2
  let D ← fsub F25519 p1.2 p2.2
  let DA ← fmul F25519 D A
  let CB ← fmul F25519 C Bm
  let s1 ← fadd F25519 DA CB
  let x3 ← fmul F25519 s1 s1
  let s2 ← fsub F25519 DA CB
  let s3 ← fmul F25519 s2 s2
  let z3 ← fmul F25519 x1 s3
  let x2 ← fmul F25519 AA BB
  let t1 ← fmul F25519 (fconst F25519 121665) E
  let t2 ← fadd F25519 AA t1
  let z2 ← fmul F25519 E t2
  pure ⟨x2, z2, x3, z3, kt⟩

/-- Bit `t` of the clamped scalar (RFC 7748 §5 `decodeScalar25519`), from its bytes. Bits 0–2
and 255 are cleared and bit 254 set by clamping: those positions are public, so the bit is a
constant there. -/
def scalarBit (kb : List W) (t : Nat) : m W :=
  if t = 254 then pure (Word.lit 0xFFFFFFFF)
  else if t < 3 ∨ 254 < t then pure (Word.lit 0)
  else Machine.bit (kb.getD (t / 8) (Word.lit 0)) (t % 8)

def ladderLoop (kb x1 : List W) : List Nat → LSt W → m (LSt W)
  | [], st => pure st
  | t :: ts, st => do
    let b ← scalarBit kb t
    let st ← lstep x1 st b
    ladderLoop kb x1 ts st

/-- The ladder: 255 steps over bits 254 … 0, then the final swap; returns projective `(X, Z)`. -/
def ladderM (kb x1 : List W) : m (List W × List W) := do
  let st ← ladderLoop kb x1 (List.range 255).reverse
    ⟨fconst F25519 1, fconst F25519 0, x1, fconst F25519 1, Word.lit 0⟩
  let p1 ← cswapRow st.sw st.x2 st.x3
  let p2 ← cswapRow st.sw st.z2 st.z3
  pure (p1.1, p2.1)

/-- X25519 on the scalar's bytes `kb` and the plain digits `ud` of the (public) u-coordinate:
the 32 little-endian bytes of the result. -/
def x25519M (kb ud : List W) : m (List W) := do
  let x1 ← ofPlain F25519 ud
  let xz ← ladderM kb x1
  let zi ← fpow F25519 xz.2 (F25519.p - 2)
  let r ← fmul F25519 xz.1 zi
  let r ← toPlain F25519 r
  unpackLE r

end Code

/-- The bytes of `k` (32, zero-extended into words; no arithmetic). -/
def bytesW (k : ByteArray) (n : Nat) : List UInt32 :=
  (List.range n).map fun i => (byteAt k i).toUInt32

/-- Words holding bytes back to a `ByteArray` (truncation; no arithmetic on the values). -/
def wordsBytes (l : List UInt32) : ByteArray := ⟨(l.map UInt32.toUInt8).toArray⟩

theorem x25519M_len {m : Type → Type} [Monad m] [Tick m] [Run m] (kb ud : List UInt32) :
    (Run.run (x25519M kb ud : m _)).length = 32 := by
  simp only [x25519M, Run.run_bind, toPlain]
  rw [(unpackLE_spec _).1, fmul_len]; rfl

@[simp] theorem wordsBytes_size (l : List UInt32) : (wordsBytes l).size = l.length := by
  simp [wordsBytes, ByteArray.size]

end LeanTLS.CT
