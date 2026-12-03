import CODE.LeanTLS
import CODE.LeanBrowse
/-!
# Correctness: Sizes

Hashes, keys and padding always have the length the standards require.
-/

namespace LeanTLSSpec

open LeanTLS LeanTLS.TLS13 in
/--PRIMARY SPEC
The encryption key derived for a connection has exactly the requested length, and its IV is always
12 bytes.
-/
def trafficKeys_sizes : Prop :=
  ∀ (s : ByteArray) (n : Nat),
    (trafficKeys s n).key.size = n ∧ (trafficKeys s n).iv.size = 12

open LeanTLS in
/--PRIMARY SPEC
Before hashing, SHA-256 pads every message to a whole number of 64-byte blocks, and SHA-384/SHA-512
to a whole number of 128-byte blocks.
-/
def hash_padding_blocks : Prop :=
  (∀ (m : ByteArray), (SHA256.pad m).size % 64 = 0) ∧
  (∀ (m : ByteArray), (SHA512.pad m).size % 128 = 0)

open LeanTLS LeanTLS.X25519 in
/--PRIMARY SPEC
Every X25519 private key is adjusted ("clamped") as RFC 7748 requires: the result is a multiple of
8, at least 2^254 and below 2^255.
-/
def x25519_clamp : Prop :=
  (∀ (n : Nat),
    clamp n % 8 = 0) ∧
  (∀ (n : Nat),
    2 ^ 254 ≤ clamp n ∧ clamp n < 2 ^ 255)

open LeanTLS LeanTLS.X25519 in
/--PRIMARY SPEC
The X25519 key-agreement computation always returns a number smaller than the prime 2^255 - 19, as
the standard requires.
-/
def ladder_lt : Prop :=
  ∀ (k u : Nat),
    ladder k u < p

end LeanTLSSpec
