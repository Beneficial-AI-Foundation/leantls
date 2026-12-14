import LeanTLS.Bytes
import LeanTLS.Leak
import LeanTLS.CT.Ladder
/-!
# X25519 (RFC 7748 §5)

Field arithmetic over `Nat` (GMP-backed at runtime).

The ladder always runs 255 steps, and its conditional swap is arithmetic (`cswap`, no branch).
`ladderXZ_trace` (in the operation-trace model of `LeanTLS.Leak`): the ladder's trace is the
same for every scalar and every u-coordinate. `LeanTLS.Spec.KeysProps.ladderXZ_eq_ref` proves the ladder equals the
textbook Montgomery ladder that branches on each scalar bit, with the textbook x-only doubling
and differential-addition formulas. Still **not constant-time**: GMP-backed `Nat` arithmetic is
variable-time in operand size, and the compiler gives no guarantees.
-/
namespace LeanTLS.X25519

def p : Nat := 2 ^ 255 - 19
def a24 : Nat := 121665

@[inline] def fadd (a b : Nat) : Nat := (a + b) % p
@[inline] def fsub (a b : Nat) : Nat := (a + p - b % p) % p
@[inline] def fmul (a b : Nat) : Nat := a * b % p

/-- `b ^ e mod m` by square-and-multiply over the low `bits` bits of `e`. -/
def powMod (b e m : Nat) (bits : Nat := 256) : Nat :=
  (List.range bits).reverse.foldl (fun r t =>
    let r := r * r % m
    if e.testBit t then r * b % m else r) (1 % m)

def finv (a : Nat) : Nat := powMod a (p - 2) p

/-- Scalar decoding with clamping, stated arithmetically:
    clear the 3 low bits, clear bit 255, set bit 254. -/
def clamp (n : Nat) : Nat := 2 ^ 254 + (n % 2 ^ 254) / 8 * 8

def decodeScalar (k : ByteArray) : Nat := clamp (decodeLE (k.extract 0 32))

/-- u-coordinate decoding: mask bit 255, reduce mod p. -/
def decodeU (u : ByteArray) : Nat := decodeLE (u.extract 0 32) % 2 ^ 255 % p

def encodeU (x : Nat) : ByteArray := leN 32 (x % p)

theorem clamp_mul8 (n : Nat) : clamp n % 8 = 0 := by
  unfold clamp; omega

theorem clamp_range (n : Nat) : 2 ^ 254 ≤ clamp n ∧ clamp n < 2 ^ 255 := by
  unfold clamp
  have h := Nat.mod_lt n (show 2 ^ 254 > 0 by decide)
  constructor <;> omega

/-- Conditional swap without a branch: `(b, a)` if `swap`, else `(a, b)` (`cswap_eq`). -/
@[inline] def cswap (swap : Bool) (a b : Nat) : Nat × Nat :=
  let m := swap.toNat
  (a * (1 - m) + b * m, b * (1 - m) + a * m)

theorem cswap_eq (swap : Bool) (a b : Nat) : cswap swap a b = if swap then (b, a) else (a, b) := by
  cases swap <;> simp [cswap]

/-- Ladder state `(x2, z2, x3, z3, swap)` (RFC 7748 §5). -/
abbrev LadderState := Nat × Nat × Nat × Nat × Bool

/-- One ladder step for scalar bit `kt`, with `x1` the input u-coordinate (RFC 7748 §5). -/
def ladderStep (x1 : Nat) (st : LadderState) (kt : Bool) : LadderState :=
  let (x2, z2, x3, z3, swap) := st
  let sw := swap ^^ kt
  let (x2, x3) := cswap sw x2 x3
  let (z2, z3) := cswap sw z2 z3
  let A := fadd x2 z2; let AA := fmul A A
  let B := fsub x2 z2; let BB := fmul B B
  let E := fsub AA BB
  let C := fadd x3 z3; let D := fsub x3 z3
  let DA := fmul D A; let CB := fmul C B
  let x3 := fmul (fadd DA CB) (fadd DA CB)
  let z3 := fmul x1 (fmul (fsub DA CB) (fsub DA CB))
  let x2 := fmul AA BB
  let z2 := fmul E (fadd AA (fmul a24 E))
  (x2, z2, x3, z3, kt)

/-- The final conditional swap: projective `(X, Z)` of the result. -/
def ladderFinish (st : LadderState) : Nat × Nat :=
  let (x2, z2, x3, z3, swap) := st
  let (x2, _) := cswap swap x2 x3
  let (z2, _) := cswap swap z2 z3
  (x2, z2)

open Leak in
/-- Montgomery ladder (RFC 7748 §5), returning projective `(X, Z)`: 255 steps over bits
254 … 0 of `k`, for every `k`, written over a `Tick` monad (`LeanTLS.Leak`). Each step is one
`ladderStep`: straight-line field operations and arithmetic swaps, no `if` and no table, so it
is reported as one event. -/
def ladderXZM {m : Type → Type} [Monad m] [Leak.Tick m] (k u : Nat) : m (Nat × Nat) := do
  let st ← loop [.op "ladderStep"] (List.range 255).reverse
    (fun st t => ladderStep u st (k.testBit t)) (1, 0, u, 1, false)
  pure (ladderFinish st)

/-- The ladder the binaries run: `ladderXZM` in `Id`. -/
def ladderXZ (k u : Nat) : Nat × Nat := Id.run (ladderXZM k u)

theorem ladderXZ_def (k u : Nat) : ladderXZ k u =
    ladderFinish ((List.range 255).reverse.foldl (fun st t => ladderStep u st (k.testBit t))
      (1, 0, u, 1, false)) := by
  (simp only [ladderXZ, ladderXZM, Leak.loop_eq_pure, pure_bind, Id.run_pure]) <;> rfl

/-- **Constant trace** (model of `LeanTLS.Leak`): the ladder reports 255 `ladderStep` events for
every scalar and every u-coordinate. The variable-time ladder that branches on the bits (or
skips leading zeros) does not have this property. GMP operand sizes are outside the model. -/
theorem ladderXZ_trace (k u : Nat) :
    Leak.trace (ladderXZM (m := Leak.Rec) k u) =
      (List.replicate 255 [Leak.Ev.op "ladderStep"]).flatten := by
  simp only [ladderXZM, Leak.trace, Leak.Rec.bind_evs, Leak.loop_evs, Leak.Rec.pure_evs,
    List.append_nil, List.length_reverse, List.length_range]

theorem ladderXZ_trace_eq (k u k' u' : Nat) :
    Leak.trace (ladderXZM (m := Leak.Rec) k u) = Leak.trace (ladderXZM (m := Leak.Rec) k' u') := by
  rw [ladderXZ_trace, ladderXZ_trace]

def ladder (k u : Nat) : Nat :=
  let r := ladderXZ k u
  fmul r.1 (finv r.2)

/-- `X25519(k, u)` on natural numbers: the reference, RFC 7748 §5 over `Nat` (GMP-backed). The
binaries do not run it; `x25519` equals it for all inputs (`x25519_eq_nat` in
`LeanTLS.CT.LadderProps`). -/
def x25519Nat (k u : ByteArray) : ByteArray := encodeU (ladder (decodeScalar k) (decodeU u))

/-- `X25519(k, u)`: 32-byte scalar, 32-byte u-coordinate → 32-byte shared value. What the
binaries run: the fixed-width ladder of `LeanTLS.CT.Ladder` (32-bit digits, Montgomery form;
the scalar bytes enter as words, the result leaves as bytes, with no `Nat` operation on either).
The u-coordinate is public (the peer's share or the base point) and is decoded with `Nat`. -/
def x25519 (k u : ByteArray) : ByteArray :=
  CT.wordsBytes (Id.run (CT.x25519M (CT.bytesW k 32) (CT.digitsOf 8 (decodeU u))))

def basepoint : ByteArray := leN 32 9

def publicKey (sk : ByteArray) : ByteArray := x25519 sk basepoint

@[simp] theorem x25519_size (k u : ByteArray) : (x25519 k u).size = 32 := by
  simp only [x25519, CT.wordsBytes_size]
  exact CT.x25519M_len (m := Id) _ _

/-- The ladder's output is always a reduced field element. This holds for any function ending
in `fmul`, so it says nothing about correctness; see `Spec.KeysProps.ladderXZ_eq_ref` and the
RFC 7748 vectors in `Spec.Kernel` for that. -/
theorem ladder_lt (k u : Nat) : ladder k u < p := by
  unfold ladder fmul
  exact Nat.mod_lt _ (by decide)

end LeanTLS.X25519
