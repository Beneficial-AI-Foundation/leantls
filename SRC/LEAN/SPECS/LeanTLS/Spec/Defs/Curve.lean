import LeanTLS.EC
import LeanTLS.ECP521
import LeanTLS.Curve.Spec
/-!
# Words the specifications use: curves and primes

Definitions only, moved here from `Curve/Pratt`, `Curve/ECDSAProps` and `Curve/Curves` so that
the specifications can be stated without importing any proof. Names and namespaces are
unchanged.
-/

namespace LeanTLS.Pratt

/-- `n` is prime: `n ≥ 2` and its only divisors are `1` and `n`. -/
def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

/-- Fermat's little theorem holds for the modulus `n`. -/
def Fermat (n : Nat) : Prop := ∀ z, z % n ≠ 0 → z ^ (n - 1) % n = 1

end LeanTLS.Pratt

namespace LeanTLS.Curve
open CurveSpec Pratt EC Der

instance : NeZero EC.P256.p := ⟨by decide +kernel⟩
instance : NeZero CurveSpec.P256.p := ⟨by decide +kernel⟩
instance : NeZero EC.P384.p := ⟨by decide +kernel⟩
instance : NeZero CurveSpec.P384.p := ⟨by decide +kernel⟩
instance : NeZero EC.P521.p := ⟨by decide +kernel⟩
instance : NeZero CurveSpec.P521.p := ⟨by decide +kernel⟩

/-- What the proofs need of a curve: `p` and `n` prime (Fermat property), `p, n > 2`, the base
point on the curve with reduced coordinates, `p` fits in `len` octets. -/
structure Good (c : EC.Curve) : Prop where
  pos : 2 < c.p
  npos : 2 < c.n
  fp : Fermat c.p
  fn : Fermat c.n
  gx : c.gx < c.p
  gy : c.gy < c.p
  gOn : c.onCurve c.gx c.gy = true
  fits : c.p ≤ 256 ^ c.len

/-- The base point as a point of the specification. -/
def Gpt (c : EC.Curve) [NeZero c.p] : Point c.p := .aff (Fin.ofNat c.p c.gx) (Fin.ofNat c.p c.gy)

end LeanTLS.Curve
