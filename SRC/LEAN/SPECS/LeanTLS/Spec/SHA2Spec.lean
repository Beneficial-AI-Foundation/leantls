/-!
# SHA-256, SHA-384, SHA-512 — the specification (FIPS 180-4)

Written from FIPS 180-4 (August 2015), with no reference to the implementation
(`LeanTLS.SHA256`, `LeanTLS.SHA512`); `LeanTLS.Spec.SHA2Props` proves that the implementation
computes these functions for every message.

* Messages are lists of octets (`List UInt8`); FIPS 180-4 works on bit strings, and every message
  LeanTLS hashes is a whole number of octets, so the padding of §5.1 is stated in octets.
* Words are `UInt32` (SHA-256) and `UInt64` (SHA-384/512); `+` is addition modulo `2^w` (§3.2),
  `ROTR`/`SHR` are §3.2's rotate and shift, and words are read and written big-endian (§3.1).
* The constants are not copied from the standard: they are computed from their definition
  (§4.2.2, §4.2.3, §5.3.2–5.3.5) as the leading bits of the fractional parts of square and cube
  roots of the first primes (`fracRoot`, with an integer root `iroot` proved correct in
  `iroot_spec`).
* The message length field is `l mod 2^64` (SHA-256) and `l mod 2^128` (SHA-384/512). FIPS
  180-4 defines the hash only for `l < 2^64` resp. `l < 2^128` bits, where this is just `l`.
-/
namespace LeanTLS.Spec.SHA2

/-! ## Constants from primes (§4.2.2, §4.2.3, §5.3) -/

/-- `p` is prime: at least 2 and no divisor `2 ≤ d < p`. -/
def isPrime (p : Nat) : Bool := 2 ≤ p && (List.range p).all fun d => d < 2 || p % d != 0

/-- The primes below 410, in increasing order: these are the first 80 primes (`primes_length`;
the 80th prime is 409). -/
def primes : List Nat := (List.range 410).filter isPrime

/-- Bit-by-bit integer `k`-th root: from the bit `2^i` down, keep a bit if the root stays `≤ n`. -/
def irootAux (k n : Nat) : Nat → Nat → Nat
  | 0, r => r
  | i + 1, r => irootAux k n i (if (r + 2 ^ i) ^ k ≤ n then r + 2 ^ i else r)

/-- `⌊n^(1/k)⌋` (`iroot_spec`). -/
def iroot (k n : Nat) : Nat := irootAux k n (n.log2 + 1) 0

/-- The first `bits` bits of the fractional part of `p^(1/k)`:
`⌊p^(1/k) · 2^bits⌋ mod 2^bits = ⌊(p · 2^(k·bits))^(1/k)⌋ mod 2^bits`. -/
def fracRoot (k bits p : Nat) : Nat := iroot k (p * 2 ^ (k * bits)) % 2 ^ bits

/-- §4.2.2: the first 32 bits of the fractional parts of the cube roots of the first 64 primes. -/
def K256 : List UInt32 := (primes.take 64).map fun p => (fracRoot 3 32 p).toUInt32

/-- §5.3.3: the first 32 bits of the fractional parts of the square roots of the first 8 primes. -/
def H256 : List UInt32 := (primes.take 8).map fun p => (fracRoot 2 32 p).toUInt32

/-- §4.2.3: the first 64 bits of the fractional parts of the cube roots of the first 80 primes. -/
def K512 : List UInt64 := (primes.take 80).map fun p => (fracRoot 3 64 p).toUInt64

/-- §5.3.5: the first 64 bits of the fractional parts of the square roots of the first 8 primes. -/
def H512 : List UInt64 := (primes.take 8).map fun p => (fracRoot 2 64 p).toUInt64

/-- §5.3.4: the first 64 bits of the fractional parts of the square roots of the 9th through
16th primes. -/
def H384 : List UInt64 := ((primes.drop 8).take 8).map fun p => (fracRoot 2 64 p).toUInt64

/-! ## Octets -/

/-- The `n`-octet big-endian representation of `x mod 256^n`. -/
def bigEndian (n x : Nat) : List UInt8 :=
  (List.range n).map fun i => (x / 256 ^ (n - 1 - i)).toUInt8

/-- The octet at position `i` (0 past the end; never read by the hash, `pad_length`). -/
def octet (P : List UInt8) (i : Nat) : UInt8 := P.getD i 0

/-! ## SHA-256 (§4.1.2, §5.1.1, §5.2.1, §6.2) -/

namespace W32

/-- §3.2: rotate right by `n` (`0 < n < 32`). -/
def ROTR (n : Nat) (x : UInt32) : UInt32 := (x >>> n.toUInt32) ||| (x <<< (32 - n).toUInt32)
/-- §3.2: shift right by `n`. -/
def SHR (n : Nat) (x : UInt32) : UInt32 := x >>> n.toUInt32

/-- §4.1.2 (4.2)–(4.7). -/
def Ch (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (~~~x &&& z)
def Maj (x y z : UInt32) : UInt32 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def Sigma0 (x : UInt32) : UInt32 := ROTR 2 x ^^^ ROTR 13 x ^^^ ROTR 22 x
def Sigma1 (x : UInt32) : UInt32 := ROTR 6 x ^^^ ROTR 11 x ^^^ ROTR 25 x
def sigma0 (x : UInt32) : UInt32 := ROTR 7 x ^^^ ROTR 18 x ^^^ SHR 3 x
def sigma1 (x : UInt32) : UInt32 := ROTR 17 x ^^^ ROTR 19 x ^^^ SHR 10 x

/-- §3.1: the word made of the four octets at `pos`, most significant first. -/
def word (P : List UInt8) (pos : Nat) : UInt32 :=
  ((octet P pos).toUInt32 <<< 24) ||| ((octet P (pos + 1)).toUInt32 <<< 16) |||
    ((octet P (pos + 2)).toUInt32 <<< 8) ||| (octet P (pos + 3)).toUInt32

/-- §5.1.1 in octets: `k` zero octets after `0x80`, the smallest with
`l + 1 + k ≡ 56 (mod 64)` (`padK_spec`), so 8 length octets complete a block. -/
def padK (l : Nat) : Nat := (64 + 56 - (l + 1) % 64) % 64

/-- §5.1.1: `M ‖ 1 ‖ 0^k ‖ (64-bit big-endian bit length)`, in octets. -/
def pad (M : List UInt8) : List UInt8 :=
  M ++ [0x80] ++ List.replicate (padK M.length) 0 ++ bigEndian 8 (8 * M.length)

/-- §5.2.1: word `j` (`0 ≤ j < 16`) of block `i` of the padded message. -/
def blockWord (P : List UInt8) (i j : Nat) : UInt32 := word P (64 * i + 4 * j)

/-- §6.2.2 step 1: the message schedule. -/
def schedule (M : Nat → UInt32) (t : Nat) : UInt32 :=
  if t < 16 then M t
  else sigma1 (schedule M (t - 2)) + schedule M (t - 7) + sigma0 (schedule M (t - 15)) +
    schedule M (t - 16)
termination_by t
decreasing_by all_goals omega

/-- The eight working variables / hash words. -/
structure Vars where
  a : UInt32
  b : UInt32
  c : UInt32
  d : UInt32
  e : UInt32
  f : UInt32
  g : UInt32
  h : UInt32

def Vars.ofList (l : List UInt32) : Vars :=
  ⟨l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0, l.getD 5 0, l.getD 6 0, l.getD 7 0⟩

def Vars.toList (v : Vars) : List UInt32 := [v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.h]

/-- §6.2.2 step 3: one round with constant `Kt` and schedule word `Wt`. -/
def round (Kt Wt : UInt32) (v : Vars) : Vars :=
  let T1 := v.h + Sigma1 v.e + Ch v.e v.f v.g + Kt + Wt
  let T2 := Sigma0 v.a + Maj v.a v.b v.c
  { h := v.g, g := v.f, f := v.e, e := v.d + T1, d := v.c, c := v.b, b := v.a, a := T1 + T2 }

/-- Rounds `0 … t-1`. -/
def rounds (W : Nat → UInt32) : Nat → Vars → Vars
  | 0, v => v
  | t + 1, v => round (K256.getD t 0) (W t) (rounds W t v)

/-- §6.2.2 steps 2–4: the intermediate hash value after one block. -/
def compress (H : Vars) (M : Nat → UInt32) : Vars :=
  let v := rounds (schedule M) 64 H
  ⟨v.a + H.a, v.b + H.b, v.c + H.c, v.d + H.d, v.e + H.e, v.f + H.f, v.g + H.g, v.h + H.h⟩

end W32

/-- **SHA-256** (§6.2): pad, process the `N` blocks from `H(0)`, output `H(N)` big-endian. -/
def sha256 (M : List UInt8) : List UInt8 :=
  let P := W32.pad M
  let H := (List.range (P.length / 64)).foldl (fun H i => W32.compress H (W32.blockWord P i))
    (W32.Vars.ofList H256)
  H.toList.flatMap fun x => bigEndian 4 x.toNat

/-! ## SHA-512 and SHA-384 (§4.1.3, §5.1.2, §5.2.2, §6.4, §6.5) -/

namespace W64

def ROTR (n : Nat) (x : UInt64) : UInt64 := (x >>> n.toUInt64) ||| (x <<< (64 - n).toUInt64)
def SHR (n : Nat) (x : UInt64) : UInt64 := x >>> n.toUInt64

/-- §4.1.3 (4.8)–(4.13). -/
def Ch (x y z : UInt64) : UInt64 := (x &&& y) ^^^ (~~~x &&& z)
def Maj (x y z : UInt64) : UInt64 := (x &&& y) ^^^ (x &&& z) ^^^ (y &&& z)
def Sigma0 (x : UInt64) : UInt64 := ROTR 28 x ^^^ ROTR 34 x ^^^ ROTR 39 x
def Sigma1 (x : UInt64) : UInt64 := ROTR 14 x ^^^ ROTR 18 x ^^^ ROTR 41 x
def sigma0 (x : UInt64) : UInt64 := ROTR 1 x ^^^ ROTR 8 x ^^^ SHR 7 x
def sigma1 (x : UInt64) : UInt64 := ROTR 19 x ^^^ ROTR 61 x ^^^ SHR 6 x

/-- §3.1: the word made of the eight octets at `pos`, most significant first. -/
def word (P : List UInt8) (pos : Nat) : UInt64 :=
  ((octet P pos).toUInt64 <<< 56) ||| ((octet P (pos + 1)).toUInt64 <<< 48) |||
    ((octet P (pos + 2)).toUInt64 <<< 40) ||| ((octet P (pos + 3)).toUInt64 <<< 32) |||
    ((octet P (pos + 4)).toUInt64 <<< 24) ||| ((octet P (pos + 5)).toUInt64 <<< 16) |||
    ((octet P (pos + 6)).toUInt64 <<< 8) ||| (octet P (pos + 7)).toUInt64

/-- §5.1.2 in octets: the smallest `k` with `l + 1 + k ≡ 112 (mod 128)`. -/
def padK (l : Nat) : Nat := (128 + 112 - (l + 1) % 128) % 128

/-- §5.1.2: `M ‖ 1 ‖ 0^k ‖ (128-bit big-endian bit length)`, in octets. -/
def pad (M : List UInt8) : List UInt8 :=
  M ++ [0x80] ++ List.replicate (padK M.length) 0 ++ bigEndian 16 (8 * M.length)

/-- §5.2.2: word `j` (`0 ≤ j < 16`) of block `i`. -/
def blockWord (P : List UInt8) (i j : Nat) : UInt64 := word P (128 * i + 8 * j)

/-- §6.4.2 step 1. -/
def schedule (M : Nat → UInt64) (t : Nat) : UInt64 :=
  if t < 16 then M t
  else sigma1 (schedule M (t - 2)) + schedule M (t - 7) + sigma0 (schedule M (t - 15)) +
    schedule M (t - 16)
termination_by t
decreasing_by all_goals omega

structure Vars where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
  g : UInt64
  h : UInt64

def Vars.ofList (l : List UInt64) : Vars :=
  ⟨l.getD 0 0, l.getD 1 0, l.getD 2 0, l.getD 3 0, l.getD 4 0, l.getD 5 0, l.getD 6 0, l.getD 7 0⟩

def Vars.toList (v : Vars) : List UInt64 := [v.a, v.b, v.c, v.d, v.e, v.f, v.g, v.h]

/-- §6.4.2 step 3. -/
def round (Kt Wt : UInt64) (v : Vars) : Vars :=
  let T1 := v.h + Sigma1 v.e + Ch v.e v.f v.g + Kt + Wt
  let T2 := Sigma0 v.a + Maj v.a v.b v.c
  { h := v.g, g := v.f, f := v.e, e := v.d + T1, d := v.c, c := v.b, b := v.a, a := T1 + T2 }

def rounds (W : Nat → UInt64) : Nat → Vars → Vars
  | 0, v => v
  | t + 1, v => round (K512.getD t 0) (W t) (rounds W t v)

/-- §6.4.2 steps 2–4. -/
def compress (H : Vars) (M : Nat → UInt64) : Vars :=
  let v := rounds (schedule M) 80 H
  ⟨v.a + H.a, v.b + H.b, v.c + H.c, v.d + H.d, v.e + H.e, v.f + H.f, v.g + H.g, v.h + H.h⟩

/-- `H(N)` from the initial value `H0`. -/
def hashWords (H0 : List UInt64) (M : List UInt8) : Vars :=
  let P := pad M
  (List.range (P.length / 128)).foldl (fun H i => compress H (blockWord P i)) (Vars.ofList H0)

end W64

/-- **SHA-512** (§6.4): `H(N)` big-endian, 64 octets. -/
def sha512 (M : List UInt8) : List UInt8 :=
  (W64.hashWords H512 M).toList.flatMap fun x => bigEndian 8 x.toNat

/-- **SHA-384** (§6.5): SHA-512's computation from the SHA-384 initial value, output truncated to
its left-most 384 bits (the first six words). -/
def sha384 (M : List UInt8) : List UInt8 :=
  ((W64.hashWords H384 M).toList.take 6).flatMap fun x => bigEndian 8 x.toNat

/-! ## Facts about the specification itself -/

theorem primes_length : primes.length = 80 := by decide +kernel

private theorem irootAux_spec (k n : Nat) : ∀ (i r : Nat), r ^ k ≤ n →
    n < (r + 2 ^ i) ^ k → (irootAux k n i r) ^ k ≤ n ∧ n < (irootAux k n i r + 1) ^ k := by
  intro i
  induction i with
  | zero => intro r h1 h2; simpa [irootAux] using And.intro h1 h2
  | succ i ih =>
    intro r h1 h2
    simp only [irootAux]
    split
    · rename_i h
      apply ih _ h
      rw [Nat.add_assoc, ← Nat.two_mul, ← Nat.pow_succ']
      exact h2
    · rename_i h
      exact ih _ h1 (by omega)

/-- `iroot k n` is the integer `k`-th root: `r^k ≤ n < (r+1)^k`. -/
theorem iroot_spec (k n : Nat) (hk : 1 ≤ k) :
    (iroot k n) ^ k ≤ n ∧ n < (iroot k n + 1) ^ k := by
  apply irootAux_spec k n
  · rw [Nat.zero_pow (by omega)]; exact Nat.zero_le _
  · rw [Nat.zero_add]
    have h1 : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
    calc n < 2 ^ (n.log2 + 1) := h1
      _ = (2 ^ (n.log2 + 1)) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (2 ^ (n.log2 + 1)) ^ k := Nat.pow_le_pow_right (Nat.two_pow_pos _) hk

/-- The padding of §5.1.1 is minimal and completes a block. -/
theorem padK_spec (l : Nat) : (l + 1 + W32.padK l) % 64 = 56 ∧ W32.padK l < 64 := by
  unfold W32.padK; omega

theorem padK512_spec (l : Nat) : (l + 1 + W64.padK l) % 128 = 112 ∧ W64.padK l < 128 := by
  unfold W64.padK; omega

end LeanTLS.Spec.SHA2
