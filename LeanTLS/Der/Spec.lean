/-!
# DER (ITU-T X.690) — the specification

This file is the *specification* side only: it says what the DER encoding of a value is, written
from X.690 (08/2015), with no reference to the parser (`LeanTLS.Der.Decode`). The theorems in
`LeanTLS.Der.Props` prove that the parser accepts exactly these encodings.

Octets are natural numbers (`List Nat`); the input of the parser always comes from a
`ByteArray`, so every octet it sees is `< 256`.

The subset of X.690 that is specified:
* identifier octets (§8.1.2): one octet, tag number `< 31` (the low-tag-number form). The
  high-tag-number form (§8.1.2.4, tag number `≥ 31`) is **refused**: X.509 does not use it.
* length octets (§8.1.3, §10.1): definite form only, the fewest octets: short form for `< 128`,
  long form with no leading zero octet otherwise. Lengths `< 2^32` (at most 4 length octets);
  longer contents are refused (no certificate is 4 GiB).
* contents: primitive (an octet string) or constructed (a concatenation of encodings), as the
  constructed bit (bit 6) of the identifier says (§8.1.2.5).
* the content rules of the universal types LeanTLS reads: BOOLEAN (§8.2, §11.1: `00` or `FF`),
  INTEGER (§8.3: two's complement, fewest octets), BIT STRING (§8.6, §11.2: unused-bit count
  `0..7`, `0` for an empty string, unused bits zero), OCTET STRING (§8.7, primitive only),
  NULL (§8.8), OBJECT IDENTIFIER (§8.19: base-128 subidentifiers, no leading `0x80`),
  UTCTime and GeneralizedTime in their DER forms (§11.7, §11.8, RFC 5280 §4.1.2.5: seconds
  present, `Z`, no fractional seconds), SEQUENCE / SET (§8.9–8.12), context-specific tags.
-/
namespace LeanTLS.Der

/-! ## Base-`B` digits -/

/-- Value of big-endian digits in base `B`. -/
def valB (B : Nat) (l : List Nat) : Nat := l.foldl (fun a d => a * B + d) 0

/-- The minimal big-endian digits of `n` in base `B ≥ 2`: no leading zero, empty for `0`. -/
def digitsB (B n : Nat) : List Nat :=
  if h : n = 0 ∨ B < 2 then [] else digitsB B (n / B) ++ [n % B]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

/-! ## Identifier, length, value -/

/-- X.690 §8.1.3 with §10.1: the definite form with the fewest octets. Below 128 one octet;
    otherwise `0x80 + k` followed by the `k` minimal big-endian octets of `n`. -/
def encLen (n : Nat) : List Nat :=
  if n < 128 then [n] else (128 + (digitsB 256 n).length) :: digitsB 256 n

/-- A DER value: a primitive one (identifier octet and content octets) or a constructed one
    (identifier octet and the values it contains). -/
inductive Value where
  | prim (tag : Nat) (content : List Nat)
  | cons (tag : Nat) (items : List Value)
  deriving Repr, Inhabited

mutual
/-- X.690 §8.1.1: identifier ‖ length ‖ contents; a constructed value's contents are the
    encodings of its items, one after the other (§8.9.2, §8.11.2, §8.14). -/
def Value.encode : Value → List Nat
  | .prim t c => t :: (encLen c.length ++ c)
  | .cons t vs => t :: (encLen (encodeAll vs).length ++ encodeAll vs)
/-- Encodings of a list of values, concatenated. -/
def encodeAll : List Value → List Nat
  | [] => []
  | v :: vs => v.encode ++ encodeAll vs
end

/-- The identifier octet `t` uses the low-tag-number form (§8.1.2.2: tag number `< 31`) and
    its constructed bit (bit 6, §8.1.2.5) is `c`. -/
def TagOk (t : Nat) (c : Bool) : Prop := t % 32 ≠ 31 ∧ (t / 32 % 2 = 1 ↔ c = true)

mutual
/-- Well-formed in the subset: low tag numbers, the constructed bit matches the form, every
    length `< 2^32`. -/
def Value.WF : Value → Prop
  | .prim t c => TagOk t false ∧ c.length < 2 ^ 32
  | .cons t vs => TagOk t true ∧ (encodeAll vs).length < 2 ^ 32 ∧ AllWF vs
/-- Every value of the list is well-formed. -/
def AllWF : List Value → Prop
  | [] => True
  | v :: vs => v.WF ∧ AllWF vs
end

/-- The identifier octet of a value. -/
def Value.tag : Value → Nat
  | .prim t _ => t
  | .cons t _ => t

/-! ## Universal types (content rules) -/

def T_BOOLEAN := 0x01
def T_INTEGER := 0x02
def T_BITSTRING := 0x03
def T_OCTETSTRING := 0x04
def T_NULL := 0x05
def T_OID := 0x06
def T_UTCTIME := 0x17
def T_GENTIME := 0x18
def T_SEQUENCE := 0x30
def T_SET := 0x31

/-- BOOLEAN (§8.2.2, §11.1): one octet, `FF` for TRUE, `00` for FALSE. -/
def boolV (b : Bool) : Value := .prim 0x01 [if b then 0xff else 0x00]

/-- Minimal two's-complement octets of a non-negative integer: its minimal digits, with a
    `00` in front when the top bit would otherwise be set (and `00` for zero). -/
def natSigned (m : Nat) : List Nat :=
  match digitsB 256 m with
  | [] => [0]
  | d :: ds => if 128 ≤ d then 0 :: d :: ds else d :: ds

/-- INTEGER contents (§8.3.2, §8.3.3): the two's-complement representation of `i` in the fewest
    octets. A negative `i` is the bitwise complement of the encoding of `-i - 1`. -/
def intBytes (i : Int) : List Nat :=
  if 0 ≤ i then natSigned i.toNat else (natSigned (-i - 1).toNat).map (255 - ·)

def intV (i : Int) : Value := .prim 0x02 (intBytes i)

/-- A BIT STRING value: the number of unused bits in the last octet and the octets. -/
structure BitStr where
  unused : Nat
  bytes : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- §8.6.2: the unused-bit count is `0..7` and `0` when there are no octets; §11.2.1 (DER):
    the unused bits are zero. -/
def BitStr.WF (b : BitStr) : Prop :=
  b.unused < 8 ∧ (b.bytes = [] → b.unused = 0) ∧ (b.bytes.getLast?.getD 0) % 2 ^ b.unused = 0

def bitsV (b : BitStr) : Value := .prim 0x03 (b.unused :: b.bytes)

/-- OCTET STRING (§8.7, primitive form, §10.2). -/
def octV (c : List Nat) : Value := .prim 0x04 c

/-- NULL (§8.8): no contents. -/
def nullV : Value := .prim 0x05 []

/-- One OID subidentifier (§8.19.2): base-128 digits, most significant first, every octet but
    the last with bit 8 set, the fewest octets (so never a leading `0x80`). -/
def b128 (n : Nat) : List Nat :=
  (digitsB 128 (n / 128)).map (· + 128) ++ [n % 128]

/-- OBJECT IDENTIFIER contents (§8.19.4): the first two arcs `x.y` form one subidentifier
    `40·x + y`, then one subidentifier per further arc. -/
def oidBytes : List Nat → List Nat
  | x :: y :: rest => b128 (40 * x + y) ++ rest.flatMap b128
  | _ => []

/-- A valid OID (X.660 / X.690 §8.19.4): at least two arcs, first arc `0`, `1` or `2`, second
    arc `< 40` under `0` and `1`. -/
def OidWF (arcs : List Nat) : Prop :=
  ∃ x y rest, arcs = x :: y :: rest ∧ x ≤ 2 ∧ (x < 2 → y < 40)

def oidV (arcs : List Nat) : Value := .prim 0x06 (oidBytes arcs)

def seqV (vs : List Value) : Value := .cons 0x30 vs
def setV (vs : List Value) : Value := .cons 0x31 vs

/-! ## Time (UTCTime, GeneralizedTime) -/

/-- A point in time as written in a certificate, and which of the two types writes it. -/
structure Time where
  generalized : Bool
  year : Nat
  month : Nat
  day : Nat
  hour : Nat
  minute : Nat
  second : Nat
  deriving Repr, DecidableEq, Inhabited

/-- Gregorian leap year. -/
def leap (y : Nat) : Bool := y % 4 = 0 && (y % 100 != 0 || y % 400 = 0)

def daysIn (y m : Nat) : Nat :=
  if m = 2 then (if leap y then 29 else 28)
  else if m = 4 ∨ m = 6 ∨ m = 9 ∨ m = 11 then 30 else 31

/-- A real calendar date and time of day (no leap second). UTCTime covers 1950–2049 (RFC 5280
    §4.1.2.5.1: `YY ≥ 50` is `19YY`, else `20YY`); GeneralizedTime has a four-digit year. -/
def Time.WF (t : Time) : Prop :=
  1 ≤ t.month ∧ t.month ≤ 12 ∧ 1 ≤ t.day ∧ t.day ≤ daysIn t.year t.month ∧
  t.hour < 24 ∧ t.minute < 60 ∧ t.second < 60 ∧
  (if t.generalized then t.year ≤ 9999 else 1950 ≤ t.year ∧ t.year ≤ 2049)

/-- Decimal digits as ASCII. -/
def dig2 (n : Nat) : List Nat := [48 + n / 10 % 10, 48 + n % 10]
def dig4 (n : Nat) : List Nat := [48 + n / 1000 % 10, 48 + n / 100 % 10, 48 + n / 10 % 10, 48 + n % 10]

/-- UTCTime `YYMMDDHHMMSSZ` (§11.8, RFC 5280 §4.1.2.5.1) or GeneralizedTime `YYYYMMDDHHMMSSZ`
    (§11.7, RFC 5280 §4.1.2.5.2: no fractional seconds). -/
def timeV (t : Time) : Value :=
  if t.generalized then
    .prim 0x18 (dig4 t.year ++ dig2 t.month ++ dig2 t.day ++ dig2 t.hour ++ dig2 t.minute ++
      dig2 t.second ++ [90])
  else
    .prim 0x17 (dig2 (t.year % 100) ++ dig2 t.month ++ dig2 t.day ++ dig2 t.hour ++
      dig2 t.minute ++ dig2 t.second ++ [90])

end LeanTLS.Der
