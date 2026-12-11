/-!
# Elliptic curves and ECDSA verification — the specification

Written from SEC 1 v2 (§2.2.1 group law, §2.3.3/§2.3.4 points, §4.1.4 verification) and
FIPS 186-5 (§6.4.2 verification) / SP 800-186 (§3.2.1 curve parameters), with no reference
to the code in `LeanTLS.EC`. `LeanTLS.Curve.Props` proves that the code computes it.

* The field `F_p` is `Fin p` (residues mod `p`, with `Fin`'s `+ - *`); division is
  multiplication by `inv x = x ^ (p - 2)`, the inverse of every non-zero `x` when `p` is prime
  (Fermat; proved as `Curve.Props.inv_mul` from a primality certificate).
* Points are the point at infinity `O` and the affine points `(x, y)`; `add` is SEC 1 §2.2.1's
  rule list, verbatim.
* `smul k P` is `k·P` by the binary expansion of `k` (`0·P = O`, `k·P = 2·(⌊k/2⌋·P) + (k mod 2)·P`);
  `smulRep k P = P + P + … + P` (`k` times) is the textbook definition, and
  `Curve.Props.smul_eq_smulRep` proves the two equal under the associativity of `add`
  (a theorem about elliptic curves that is not proved here).
* `Verify` is SEC 1 §4.1.4 / FIPS 186-5 §6.4.2 on a hash value `H`.
-/
namespace LeanTLS.CurveSpec

section Field
variable {p : Nat} [NeZero p]

/-- Division in `F_p`: `x / y = x · y ^ (p - 2)`. -/
def inv (x : Fin p) : Fin p := x ^ (p - 2)

end Field

/-- A point of `E(F_p)`: the point at infinity or an affine point. -/
inductive Point (p : Nat) where
  | inf
  | aff (x y : Fin p)
  deriving DecidableEq

section Group
variable {p : Nat} [NeZero p]

/-- `(x, y)` satisfies `y² = x³ + a·x + b` (SEC 1 §2.2.1); `O` is on every curve. -/
def OnCurve (a b : Fin p) : Point p → Prop
  | .inf => True
  | .aff x y => y ^ 2 = x ^ 3 + a * x + b

/-- SEC 1 §2.2.1, the addition rules for `E(F_p)`:
1. `O + O = O`; 2. `(x, y) + O = O + (x, y) = (x, y)`; 3. `(x, y) + (x, -y) = O`;
4. for `x₁ ≠ x₂`: `λ = (y₂ - y₁)/(x₂ - x₁)`, `x₃ = λ² - x₁ - x₂`, `y₃ = λ(x₁ - x₃) - y₁`;
5. for `y₁ ≠ 0` (doubling): `λ = (3x₁² + a)/(2y₁)`, `x₃ = λ² - 2x₁`, `y₃ = λ(x₁ - x₃) - y₁`. -/
def add (a : Fin p) : Point p → Point p → Point p
  | .inf, Q => Q
  | P, .inf => P
  | .aff x₁ y₁, .aff x₂ y₂ =>
    if x₁ = x₂ then
      if y₁ + y₂ = 0 then .inf
      else
        let l := (3 * x₁ ^ 2 + a) * inv (2 * y₁)
        let x₃ := l ^ 2 - 2 * x₁
        .aff x₃ (l * (x₁ - x₃) - y₁)
    else
      let l := (y₂ - y₁) * inv (x₂ - x₁)
      let x₃ := l ^ 2 - x₁ - x₂
      .aff x₃ (l * (x₁ - x₃) - y₁)

/-- `k·P` by the binary expansion of `k`. -/
def smul (a : Fin p) (k : Nat) (P : Point p) : Point p :=
  if k = 0 then .inf
  else
    let Q := smul a (k / 2) P
    let D := add a Q Q
    if k % 2 = 1 then add a D P else D
termination_by k
decreasing_by omega

/-- `k·P = P + P + … + P` (`k` summands). -/
def smulRep (a : Fin p) : Nat → Point p → Point p
  | 0, _ => .inf
  | k + 1, P => add a (smulRep a k P) P

end Group

/-! ## Curve parameters (SP 800-186 §3.2.1, SEC 2 §2.4–2.6) -/

/-- Domain parameters: the field prime `p`, coefficients `a`, `b` of `y² = x³ + ax + b`, the
base point `G = (gx, gy)`, its prime order `n`, and `nlen`, the bit length of `n`. -/
structure Domain where
  p : Nat
  a : Int
  b : Nat
  gx : Nat
  gy : Nat
  n : Nat
  nlen : Nat

def P256 : Domain where
  p := 2 ^ 256 - 2 ^ 224 + 2 ^ 192 + 2 ^ 96 - 1
  a := -3
  b := 0x5ac635d8aa3a93e7b3ebbd55769886bc651d06b0cc53b0f63bce3c3e27d2604b
  gx := 0x6b17d1f2e12c4247f8bce6e563a440f277037d812deb33a0f4a13945d898c296
  gy := 0x4fe342e2fe1a7f9b8ee7eb4a7c0f9e162bce33576b315ececbb6406837bf51f5
  n := 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551
  nlen := 256

def P384 : Domain where
  p := 2 ^ 384 - 2 ^ 128 - 2 ^ 96 + 2 ^ 32 - 1
  a := -3
  b := 0xb3312fa7e23ee7e4988e056be3f82d19181d9c6efe8141120314088f5013875ac656398d8a2ed19d2a85c8edd3ec2aef
  gx := 0xaa87ca22be8b05378eb1c71ef320ad746e1d3b628ba79b9859f741e082542a385502f25dbf55296c3a545e3872760ab7
  gy := 0x3617de4a96262c6f5d9e98bf9292dc29f8f41dbd289a147ce9da3113b5f0b8c00a60b1ce1d7e819d7a431d7c90ea0e5f
  n := 0xffffffffffffffffffffffffffffffffffffffffffffffffc7634d81f4372ddf581a0db248b0a77aecec196accc52973
  nlen := 384

def P521 : Domain where
  p := 2 ^ 521 - 1
  a := -3
  b := 0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00
  gx := 0x00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66
  gy := 0x011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650
  n := 0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409
  nlen := 521

/-! ## ECDSA verification (SEC 1 §4.1.4, FIPS 186-5 §6.4.2) -/

/-- The bits of an octet string, most significant bit of the first octet first. -/
def bitsOf (H : List Nat) : List Bool :=
  H.flatMap fun o => [o.testBit 7, o.testBit 6, o.testBit 5, o.testBit 4,
    o.testBit 3, o.testBit 2, o.testBit 1, o.testBit 0]

/-- A bit string read as a big-endian integer. -/
def bitsVal (l : List Bool) : Nat := l.foldl (fun acc b => 2 * acc + b.toNat) 0

/-- SEC 1 §4.1.4 step 3–4 (FIPS 186-5 §6.4.2 step 4): `e` is the integer value of the leftmost
`nlen` bits of the hash (all of it if it is shorter). -/
def hashInt (nlen : Nat) (H : List Nat) : Nat := bitsVal ((bitsOf H).take nlen)

variable (D : Domain) [NeZero D.p]

/-- The curve coefficients as field elements. -/
def Domain.fa : Fin D.p := Fin.ofNat D.p (D.a % D.p).toNat
def Domain.fb : Fin D.p := Fin.ofNat D.p D.b
/-- The base point `G`. -/
def Domain.G : Point D.p := .aff (Fin.ofNat D.p D.gx) (Fin.ofNat D.p D.gy)

/-- **ECDSA verification** of `(r, s)` on the hash value `H` (an octet string) under the public
key `Q`, SEC 1 §4.1.4 / FIPS 186-5 §6.4.2:
1. `r` and `s` are integers in `[1, n - 1]`;
2. `e` = the leftmost `nlen` bits of `H` (`hashInt`);
3. `w = s⁻¹ mod n`, `u₁ = e·w mod n`, `u₂ = r·w mod n`;
4. `R = u₁·G + u₂·Q`, and `R ≠ O`;
5. `v = x_R mod n`; accept iff `v = r`. -/
def Verify (Q : Point D.p) (H : List Nat) (r s : Nat) : Prop :=
  1 ≤ r ∧ r < D.n ∧ 1 ≤ s ∧ s < D.n ∧
  ∃ w, w < D.n ∧ s * w % D.n = 1 ∧
    ∃ x y, add D.fa (smul D.fa (hashInt D.nlen H * w % D.n) D.G) (smul D.fa (r * w % D.n) Q) =
        .aff x y ∧ x.val % D.n = r

/-- A public key: an affine point on the curve (SEC 1 §3.2.2.1 partial validation; with
cofactor 1, every such point is in the group generated by `G`). -/
def PublicKeyOk (Q : Point D.p) : Prop := Q ≠ .inf ∧ OnCurve D.fa D.fb Q

end LeanTLS.CurveSpec
