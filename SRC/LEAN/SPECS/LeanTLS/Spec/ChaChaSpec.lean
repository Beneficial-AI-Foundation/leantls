/-!
# ChaCha20, Poly1305 and ChaCha20-Poly1305 — the specification (RFC 8439)

Written from RFC 8439 (§2.1–§2.5, §2.6, §2.8), with no reference to the implementation
(`LeanTLS.ChaCha20`, `LeanTLS.Poly1305`, `LeanTLS.AEAD`); `LeanTLS.Spec.ChaChaProps` proves that
the functions the binaries call compute these.

* Octet strings are `List UInt8`; an octet beyond the end of a string reads as 0 (`oct`), which
  only matters for inputs shorter than the RFC's fixed sizes (32-byte key, 12-byte nonce).
* 32-bit words are natural numbers below `2^32`; `+` is addition modulo `2^32`, `^` is XOR and
  `<<< n` is the `n`-bit left rotation, defined arithmetically (§2.1):
  `rotl n x = (x · 2^n) mod 2^32 + ⌊x / 2^(32-n)⌋`.
* The ChaCha state is the function from word index (0–15) to word, updated one index at a time
  as the RFC's pseudocode does.
-/
namespace LeanTLS.Spec.ChaCha

abbrev Octets := List UInt8

/-- Octet `i` of `s`, `0` past the end. -/
def oct (s : Octets) (i : Nat) : Nat := (s.getD i 0).toNat

/-! ## §2.1 The quarter round on 32-bit words -/

def W : Nat := 2 ^ 32

/-- Addition modulo `2^32`. -/
def add (a b : Nat) : Nat := (a + b) % W

/-- Bitwise XOR. -/
def xor (a b : Nat) : Nat := a ^^^ b

/-- `<<< n`: `n`-bit left rotation of a 32-bit word ("roll"), for `0 < n < 32`. -/
def rotl (x n : Nat) : Nat := x * 2 ^ n % W + x / 2 ^ (32 - n)

/-- The state: word index → word. -/
abbrev State := Nat → Nat

/-- Replace word `i`. -/
def upd (s : State) (i v : Nat) : State := fun j => if j = i then v else s j

/-- §2.1/§2.2 `QUARTERROUND(a, b, c, d)` on the state:
```
a += b; d ^= a; d <<<= 16;
c += d; b ^= c; b <<<= 12;
a += b; d ^= a; d <<<= 8;
c += d; b ^= c; b <<<= 7;
``` -/
def quarterRound (s : State) (a b c d : Nat) : State :=
  let s := upd s a (add (s a) (s b))
  let s := upd s d (rotl (xor (s d) (s a)) 16)
  let s := upd s c (add (s c) (s d))
  let s := upd s b (rotl (xor (s b) (s c)) 12)
  let s := upd s a (add (s a) (s b))
  let s := upd s d (rotl (xor (s d) (s a)) 8)
  let s := upd s c (add (s c) (s d))
  upd s b (rotl (xor (s b) (s c)) 7)

/-! ## §2.3 The ChaCha20 block function -/

/-- Little-endian 32-bit word from octets `i … i+3` of `s`. -/
def le32 (s : Octets) (i : Nat) : Nat :=
  oct s i + 256 * oct s (i + 1) + 65536 * oct s (i + 2) + 16777216 * oct s (i + 3)

/-- §2.3: words 0–3 are the constants `0x61707865, 0x3320646e, 0x79622d32, 0x6b206574`; words
4–11 the key read as eight little-endian words; word 12 the block counter; words 13–15 the
nonce read as three little-endian words. The counter is a 32-bit word (taken modulo `2^32`). -/
def initial (key : Octets) (counter : Nat) (nonce : Octets) : State := fun i =>
  if i = 0 then 0x61707865 else if i = 1 then 0x3320646e else if i = 2 then 0x79622d32
  else if i = 3 then 0x6b206574 else if i < 12 then le32 key (4 * (i - 4))
  else if i = 12 then counter % W else le32 nonce (4 * (i - 13))

/-- §2.3 `inner_block`: a column round, then a diagonal round. -/
def innerBlock (s : State) : State :=
  let s := quarterRound s 0 4 8 12
  let s := quarterRound s 1 5 9 13
  let s := quarterRound s 2 6 10 14
  let s := quarterRound s 3 7 11 15
  let s := quarterRound s 0 5 10 15
  let s := quarterRound s 1 6 11 12
  let s := quarterRound s 2 7 8 13
  quarterRound s 3 4 9 14

/-- `inner_block` applied `k` times. -/
def rounds : Nat → State → State
  | 0, s => s
  | k + 1, s => rounds k (innerBlock s)

/-- §2.3 `serialize`: the 16 words in order, each little-endian: octet `i` is octet `i mod 4`
of word `⌊i/4⌋`. -/
def serialize (s : State) : Octets :=
  (List.range 64).map fun i => (s (i / 4) / 256 ^ (i % 4) % 256).toUInt8

/-- §2.3 `chacha20_block(key, counter, nonce)`: 10 double rounds (20 rounds), then the input
state is added word by word, and the result serialized: 64 octets. -/
def block (key : Octets) (counter : Nat) (nonce : Octets) : Octets :=
  let s0 := initial key counter nonce
  let s := rounds 10 s0
  serialize fun i => add (s i) (s0 i)

/-! ## §2.4 ChaCha20 encryption -/

/-- §2.4 `chacha20_encrypt(key, counter, nonce, plaintext)`: the key stream is the blocks for
counters `counter, counter + 1, …`, and the plaintext is XORed with it: octet `i` of the output
is plaintext octet `i` XOR octet `i mod 64` of block `counter + ⌊i/64⌋` (the last, partial block
uses only the octets it needs). -/
def encrypt (key : Octets) (counter : Nat) (nonce : Octets) (pt : Octets) : Octets :=
  (List.range pt.length).map fun i =>
    (pt.getD i 0) ^^^ (block key (counter + i / 64) nonce).getD (i % 64) 0

/-! ## §2.5 Poly1305 -/

/-- `le_bytes_to_num`: an octet string as a little-endian number. -/
def leNum (s : Octets) : Nat := s.foldr (fun b acc => b.toNat + 256 * acc) 0

/-- `num_to_n_le_bytes`: the `n` low octets of `x`, little-endian. -/
def numToLE (n x : Nat) : Octets := (List.range n).map fun i => (x / 256 ^ i % 256).toUInt8

/-- §2.5.1 `clamp(r): r &= 0x0ffffffc0ffffffc0ffffffc0fffffff` (octets 3, 7, 11, 15 keep their
low 4 bits; octets 4, 8, 12 have their 2 low bits cleared). -/
def clamp (r : Nat) : Nat := r &&& 0x0ffffffc0ffffffc0ffffffc0fffffff

/-- The prime `2^130 - 5`. -/
def P : Nat := 2 ^ 130 - 5

/-- §2.5.1 `poly1305_mac(msg, key)`:
```
r = le_bytes_to_num(key[0..15]); clamp(r); s = le_bytes_to_num(key[16..31]); a = 0
p = (1<<130)-5
for i = 1 upto ceil(msg length in bytes / 16)
   n = le_bytes_to_num(msg[((i-1)*16)..(i*16)] | [0x01])
   a += n; a = (r * a) % p
a += s
return num_to_16_le_bytes(a)
``` -/
def poly1305 (key msg : Octets) : Octets :=
  let r := clamp (leNum (key.take 16))
  let s := leNum ((key.drop 16).take 16)
  let nblocks := (msg.length + 15) / 16
  let a := (List.range nblocks).foldl (fun a i =>
      let n := leNum ((msg.drop (16 * i)).take 16 ++ [0x01])
      (r * (a + n)) % P) 0
  numToLE 16 (a + s)

/-! ## §2.6 and §2.8 ChaCha20-Poly1305 -/

/-- §2.6 `poly1305_key_gen(key, nonce)`: the first 32 octets of the block for counter 0. -/
def polyKeyGen (key nonce : Octets) : Octets := (block key 0 nonce).take 32

/-- §2.8 `pad16(x)`: zeros up to a multiple of 16 octets (nothing if already a multiple). -/
def pad16 (x : Octets) : Octets :=
  if x.length % 16 = 0 then [] else List.replicate (16 - x.length % 16) 0

/-- §2.8 `mac_data = aad | pad16(aad) | ciphertext | pad16(ciphertext) |
num_to_8_le_bytes(aad.length) | num_to_8_le_bytes(ciphertext.length)`. -/
def macData (aad ct : Octets) : Octets :=
  aad ++ pad16 aad ++ ct ++ pad16 ct ++ numToLE 8 aad.length ++ numToLE 8 ct.length

/-- §2.8 `chacha20_aead_encrypt(aad, key, nonce, plaintext)` (the 96-bit nonce given whole):
`(ciphertext, tag)`. -/
def aeadEncrypt (aad key nonce pt : Octets) : Octets × Octets :=
  let otk := polyKeyGen key nonce
  let ct := encrypt key 1 nonce pt
  (ct, poly1305 otk (macData aad ct))

/-- §2.8 decryption: the tag is recomputed over the received ciphertext and compared with the
received tag; on a match the plaintext is `chacha20_encrypt` of the ciphertext with counter 1,
otherwise the result is FAIL (`none`). -/
def aeadDecrypt (aad key nonce ct tag : Octets) : Option Octets :=
  if poly1305 (polyKeyGen key nonce) (macData aad ct) = tag then some (encrypt key 1 nonce ct)
  else none

end LeanTLS.Spec.ChaCha
