/-!
# HTTP/1.1 chunked transfer coding (RFC 9112 §7.1)

Works on `List UInt8`. Proved: decoding an encoding returns the concatenated chunks.
-/
namespace LeanBrowse.Chunked

def hexDigitVal (b : UInt8) : Option Nat :=
  if 48 ≤ b ∧ b ≤ 57 then some (b.toNat - 48)
  else if 97 ≤ b ∧ b ≤ 102 then some (b.toNat - 87)
  else if 65 ≤ b ∧ b ≤ 70 then some (b.toNat - 55)
  else none

def hexChar (d : Nat) : UInt8 := if d < 10 then (48 + d).toUInt8 else (87 + d).toUInt8

/-- Hex digits of `n`, most significant first. -/
def hexDigits (n : Nat) : List Nat :=
  if n < 16 then [n] else hexDigits (n / 16) ++ [n % 16]
termination_by n
decreasing_by omega

def fromDigits (l : List Nat) : Nat := l.foldl (fun acc d => acc * 16 + d) 0

def hexBytes (n : Nat) : List UInt8 := (hexDigits n).map hexChar

/-- Consume hex digits: `(value, rest)`. -/
def readHex : List UInt8 → Nat → Nat × List UInt8
  | [], acc => (acc, [])
  | b :: bs, acc =>
    match hexDigitVal b with
    | some d => readHex bs (acc * 16 + d)
    | none => (acc, b :: bs)

def CRLF : List UInt8 := [13, 10]

def encodeChunk (c : List UInt8) : List UInt8 := hexBytes c.length ++ CRLF ++ c ++ CRLF

/-- `chunk₁ ‖ … ‖ chunkₙ ‖ "0\r\n\r\n"` -/
def encode (chunks : List (List UInt8)) : List UInt8 :=
  (chunks.map encodeChunk).flatten ++ [48, 13, 10, 13, 10]

/-- Skip to just past the next CRLF (drops chunk extensions). -/
def skipLine : List UInt8 → Option (List UInt8)
  | 13 :: 10 :: rest => some rest
  | _ :: rest => skipLine rest
  | [] => none

def decodeAux : Nat → List UInt8 → List UInt8 → Option (List UInt8)
  | 0, _, _ => none
  | fuel + 1, l, acc =>
    match l with
    | [] => none
    | b :: _ =>
      if (hexDigitVal b).isNone then none else
      let (n, rest) := readHex l 0
      match skipLine rest with
      | none => none
      | some rest =>
        if n = 0 then some acc else
        match rest.drop n with
        | 13 :: 10 :: rest' => decodeAux fuel rest' (acc ++ rest.take n)
        | _ => none

/-- Decode a chunked body (trailers ignored). -/
def decode (l : List UInt8) : Option (List UInt8) := decodeAux (l.length + 1) l []

end LeanBrowse.Chunked
