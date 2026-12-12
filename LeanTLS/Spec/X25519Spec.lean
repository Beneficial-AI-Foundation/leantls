/-!
# X25519 — the specification (RFC 7748 §5)

Written from RFC 7748 §5, with no reference to the implementation (`LeanTLS.X25519`);
`LeanTLS.Spec.X25519Props` proves that `X25519.x25519` computes `x25519` below for every input.

* The field is `GF(p)`, `p = 2^255 - 19`, as `Fin p` with `Fin`'s `+ - *` (all modulo `p`) and
  `^`; division is the RFC's `x_2 * (z_2^(p - 2))`.
* Octet strings are `List UInt8`; the inputs are read as 32 octets, an octet past the end
  reading as 0 (the RFC's inputs are always 32 octets).
* `decodeScalar25519`, `decodeUCoordinate`, `encodeUCoordinate`, `cswap` and the ladder follow
  the RFC's pseudocode line by line; `cswap` is the RFC's conditional swap, stated as a choice.
-/
namespace LeanTLS.Spec.X25519

abbrev Octets := List UInt8

def p : Nat := 2 ^ 255 - 19

instance : NeZero p := ⟨by decide⟩

/-- The field `GF(p)`. -/
abbrev F := Fin p

/-- `bits = 255`, `a24 = 121665`. -/
def bits : Nat := 255
def a24 : F := 121665

/-- The 32 octets of an input (`0` past the end). -/
def octets32 (b : Octets) : Octets := (List.range 32).map fun i => b.getD i 0

/-- `decodeLittleEndian(b, bits) = sum([b[i] << 8*i for i in range((bits+7)/8)])`, here over
the `(255 + 7) / 8 = 32` octets. -/
def decodeLittleEndian (b : Octets) : Nat :=
  ((List.range ((bits + 7) / 8)).map fun i => (b.getD i 0).toNat * 2 ^ (8 * i)).sum

/-- `decodeUCoordinate(u, bits)`: for `bits = 255`, the last octet is masked with
`(1 << (bits % 8)) - 1 = 0x7f`, then decoded little-endian (no reduction modulo `p`). -/
def decodeUCoordinate (u : Octets) : Nat :=
  let u := octets32 u
  decodeLittleEndian (u.set 31 (u.getD 31 0 &&& 0x7f))

/-- `decodeScalar25519(k)`: `k[0] &= 248; k[31] &= 127; k[31] |= 64`, then little-endian. -/
def decodeScalar25519 (k : Octets) : Nat :=
  let k := octets32 k
  let k := k.set 0 (k.getD 0 0 &&& 248)
  let k := k.set 31 ((k.getD 31 0 &&& 127) ||| 64)
  decodeLittleEndian k

/-- `encodeUCoordinate(u)`: `u = u % p`, then 32 octets little-endian. -/
def encodeUCoordinate (u : F) : Octets :=
  (List.range 32).map fun i => (u.val / 256 ^ i % 256).toUInt8

/-- `cswap(swap, x_2, x_3)`: `(x_3, x_2)` if `swap = 1`, else `(x_2, x_3)`. -/
def cswap (swap : Nat) (a b : F) : F × F := if swap = 1 then (b, a) else (a, b)

/-- Ladder state `(x_2, z_2, x_3, z_3, swap)`. -/
structure St where
  x2 : F
  z2 : F
  x3 : F
  z3 : F
  swap : Nat

/-- One iteration of the RFC's loop for bit `t`:
```
k_t = (k >> t) & 1
swap ^= k_t
(x_2, x_3) = cswap(swap, x_2, x_3)
(z_2, z_3) = cswap(swap, z_2, z_3)
swap = k_t
A = x_2 + z_2;  AA = A^2;  B = x_2 - z_2;  BB = B^2;  E = AA - BB
C = x_3 + z_3;  D = x_3 - z_3;  DA = D * A;  CB = C * B
x_3 = (DA + CB)^2;  z_3 = x_1 * (DA - CB)^2
x_2 = AA * BB;  z_2 = E * (AA + a24 * E)
``` -/
def step (k : Nat) (x1 : F) (s : St) (t : Nat) : St :=
  let kt := (k >>> t) % 2
  let swap := s.swap ^^^ kt
  let (x2, x3) := cswap swap s.x2 s.x3
  let (z2, z3) := cswap swap s.z2 s.z3
  let swap := kt
  let A := x2 + z2
  let AA := A ^ 2
  let B := x2 - z2
  let BB := B ^ 2
  let E := AA - BB
  let C := x3 + z3
  let D := x3 - z3
  let DA := D * A
  let CB := C * B
  ⟨AA * BB, E * (AA + a24 * E), (DA + CB) ^ 2, x1 * (DA - CB) ^ 2, swap⟩

/-- The ladder, RFC 7748 §5:
```
x_1 = u; x_2 = 1; z_2 = 0; x_3 = u; z_3 = 1; swap = 0
For t = bits-1 down to 0: (step)
(x_2, x_3) = cswap(swap, x_2, x_3); (z_2, z_3) = cswap(swap, z_2, z_3)
Return x_2 * (z_2^(p - 2))
``` -/
def ladder (k u : Nat) : F :=
  let x1 : F := Fin.ofNat p u
  let s := ((List.range bits).reverse).foldl (step k x1) ⟨1, 0, x1, 1, 0⟩
  let x2 := (cswap s.swap s.x2 s.x3).1
  let z2 := (cswap s.swap s.z2 s.z3).1
  x2 * z2 ^ (p - 2)

/-- `X25519(k, u) = encodeUCoordinate(ladder(decodeScalar25519(k), decodeUCoordinate(u)))`. -/
def x25519 (k u : Octets) : Octets :=
  encodeUCoordinate (ladder (decodeScalar25519 k) (decodeUCoordinate u))

end LeanTLS.Spec.X25519
