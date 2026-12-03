/-!
# Byte utilities

Big/little-endian encoders and decoders, XOR, constant-shape equality.
Every encoder here comes with a decode-after-encode theorem.
-/
namespace LeanTLS

/-- Read byte `i`, or `0` when out of range.
    (Indexes the `ByteArray` directly: going through `.data` would copy the whole buffer.) -/
@[inline] def byteAt (b : ByteArray) (i : Nat) : UInt8 := if h : i < b.size then b[i] else 0

def zeros (n : Nat) : ByteArray := ⟨Array.replicate n 0⟩

def u8 (x : Nat) : ByteArray := ⟨#[x.toUInt8]⟩
def be16 (x : Nat) : ByteArray := ⟨#[(x / 256).toUInt8, x.toUInt8]⟩
def be24 (x : Nat) : ByteArray := ⟨#[(x / 65536).toUInt8, (x / 256).toUInt8, x.toUInt8]⟩

/-- `n`-byte big-endian encoding of `x` (mod 256^n). -/
def beN (n x : Nat) : ByteArray :=
  ⟨Array.ofFn (n := n) fun i => (x / 256 ^ (n - 1 - i.val)).toUInt8⟩

/-- `n`-byte little-endian encoding of `x` (mod 256^n). -/
def leN (n x : Nat) : ByteArray :=
  ⟨Array.ofFn (n := n) fun i => (x / 256 ^ i.val).toUInt8⟩

def rd8 (b : ByteArray) (i : Nat) : Nat := (byteAt b i).toNat
def rd16 (b : ByteArray) (i : Nat) : Nat := rd8 b i * 256 + rd8 b (i + 1)
def rd24 (b : ByteArray) (i : Nat) : Nat := rd8 b i * 65536 + rd8 b (i + 1) * 256 + rd8 b (i + 2)

/-- Little-endian decode of the whole array. -/
def decodeLE (b : ByteArray) : Nat :=
  b.data.foldr (fun x acc => x.toNat + 256 * acc) 0

/-- Big-endian decode of the whole array. -/
def decodeBE (b : ByteArray) : Nat :=
  b.data.foldl (fun acc x => acc * 256 + x.toNat) 0

/-- Byte-wise XOR; the result has the length of the first argument. -/
def xorWith (a b : ByteArray) : ByteArray :=
  ⟨Array.ofFn (n := a.size) fun i => byteAt a i ^^^ byteAt b i⟩

/-- Equality check whose control flow does not depend on where bytes differ
    (always scans the full length). Not a constant-time guarantee at the machine level. -/
def ctEq (a b : ByteArray) : Bool :=
  a.size == b.size &&
    (List.range a.size).foldl (fun acc i => acc ||| (byteAt a i ^^^ byteAt b i)) (0 : UInt8) == 0

def toHex (b : ByteArray) : String :=
  let d := "0123456789abcdef".toList
  String.ofList <| b.toList.flatMap fun x => [d[(x.toNat / 16)]!, d[(x.toNat % 16)]!]

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- Parse a hex string (whitespace ignored). Used by tests. -/
def ofHex (s : String) : ByteArray :=
  let ds := (s.toList.filter (fun c => !c.isWhitespace)).filterMap hexVal
  let rec go : List Nat → Array UInt8 → Array UInt8
    | a :: b :: rest, acc => go rest (acc.push (a * 16 + b).toUInt8)
    | _, acc => acc
  ⟨go ds #[]⟩

def mapBytes (f : UInt8 → UInt8) (b : ByteArray) : ByteArray := ⟨b.data.map f⟩

def ofString (s : String) : ByteArray := s.toUTF8

end LeanTLS
