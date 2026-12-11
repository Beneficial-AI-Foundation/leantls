import LeanTLS.Bytes
/-!
# SHA-512 and SHA-384 (FIPS 180-4)
-/
namespace LeanTLS.SHA512

def K : Array UInt64 := #[
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

/-- Hash state / working variables `a … h` (FIPS 180-4 §6.4.2). -/
structure State where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  e : UInt64
  f : UInt64
  g : UInt64
  h : UInt64

@[inline] def State.add (x y : State) : State :=
  ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d, x.e + y.e, x.f + y.f, x.g + y.g, x.h + y.h⟩

def H512 : State :=
  ⟨0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
   0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179⟩

def H384 : State :=
  ⟨0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939,
   0x67332667ffc00b31, 0x8eb44a8768581511, 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4⟩

@[inline] def rotr (x : UInt64) (n : UInt64) : UInt64 := (x >>> n) ||| (x <<< (64 - n))

/-- Zero bytes so that `len + 1 + z + 16 ≡ 0 (mod 128)`. -/
def padZeros (len : Nat) : Nat := (239 - len % 128) % 128

def pad (m : ByteArray) : ByteArray :=
  m ++ u8 0x80 ++ zeros (padZeros m.size) ++ beN 16 (m.size * 8)

theorem pad_size_mod (m : ByteArray) : (pad m).size % 128 = 0 := by
  simp [pad, ByteArray.size_append]; unfold padZeros; omega

@[inline] def word (b : ByteArray) (i : Nat) : UInt64 :=
  ((byteAt b i).toUInt64 <<< 56) ||| ((byteAt b (i+1)).toUInt64 <<< 48) |||
  ((byteAt b (i+2)).toUInt64 <<< 40) ||| ((byteAt b (i+3)).toUInt64 <<< 32) |||
  ((byteAt b (i+4)).toUInt64 <<< 24) ||| ((byteAt b (i+5)).toUInt64 <<< 16) |||
  ((byteAt b (i+6)).toUInt64 <<< 8) ||| (byteAt b (i+7)).toUInt64

@[inline] def ssig0 (x : UInt64) : UInt64 := rotr x 1 ^^^ rotr x 8 ^^^ (x >>> 7)
@[inline] def ssig1 (x : UInt64) : UInt64 := rotr x 19 ^^^ rotr x 61 ^^^ (x >>> 6)

/-- Message schedule of the 128-byte block at offset `off`: its 16 words, then 64 more. -/
def schedule (blk : ByteArray) (off : Nat) : Array UInt64 :=
  Nat.fold 64 (fun i _ w =>
      w.push (ssig1 w[i + 14]! + w[i + 9]! + ssig0 w[i + 1]! + w[i]!))
    (Array.ofFn (n := 16) fun t => word blk (off + 8 * t.val))

/-- Round `t` on the working variables. -/
@[inline] def round (w : Array UInt64) (t : Nat) (s : State) : State :=
  let S1 := rotr s.e 14 ^^^ rotr s.e 18 ^^^ rotr s.e 41
  let ch := (s.e &&& s.f) ^^^ ((~~~s.e) &&& s.g)
  let t1 := s.h + S1 + ch + K[t]! + w[t]!
  let S0 := rotr s.a 28 ^^^ rotr s.a 34 ^^^ rotr s.a 39
  let maj := (s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c)
  let t2 := S0 + maj
  ⟨t1 + t2, s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

def compress (h : State) (blk : ByteArray) (off : Nat) : State :=
  let w := schedule blk off
  (Nat.fold 80 (fun t _ s => round w t s) h).add h

/-- The state big-endian: all 8 words (SHA-512). -/
def digest512 (h : State) : ByteArray :=
  beN 8 h.a.toNat ++ beN 8 h.b.toNat ++ beN 8 h.c.toNat ++ beN 8 h.d.toNat ++
    beN 8 h.e.toNat ++ beN 8 h.f.toNat ++ beN 8 h.g.toNat ++ beN 8 h.h.toNat

/-- The first 6 words big-endian (SHA-384: the left-most 384 bits). -/
def digest384 (h : State) : ByteArray :=
  beN 8 h.a.toNat ++ beN 8 h.b.toNat ++ beN 8 h.c.toNat ++ beN 8 h.d.toNat ++
    beN 8 h.e.toNat ++ beN 8 h.f.toNat

def core (iv : State) (m : ByteArray) : State :=
  let p := pad m
  (List.range (p.size / 128)).foldl (fun h k => compress h p (128 * k)) iv

def hash512 (m : ByteArray) : ByteArray := digest512 (core H512 m)
def hash384 (m : ByteArray) : ByteArray := digest384 (core H384 m)

@[simp] theorem hash512_size (m : ByteArray) : (hash512 m).size = 64 := by
  simp [hash512, digest512, ByteArray.size_append]
@[simp] theorem hash384_size (m : ByteArray) : (hash384 m).size = 48 := by
  simp [hash384, digest384, ByteArray.size_append]

end LeanTLS.SHA512
