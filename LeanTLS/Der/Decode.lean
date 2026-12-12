import LeanTLS.Der.Spec
/-!
# DER parser

The code that runs. It is written separately from the specification (`LeanTLS.Der.Spec`, an
encoder) and `LeanTLS.Der.Props` proves that the two agree: `parse s = some (v, rest)` exactly
when `v` is well-formed and `s = v.encode ++ rest`.

The parser works on a list of octets (`ByteArray.data.toList` mapped to `Nat`), is total, and
recurses on a fuel argument that is never smaller than the input length.
-/
namespace LeanTLS.Der

/-- Length octets (§8.1.3): the short form, or the long form with 1–4 octets that has no
    leading zero and encodes a value `≥ 128` (DER, §10.1). The indefinite form (`0x80`) and
    longer forms are refused. -/
def readLen : List Nat → Option (Nat × List Nat)
  | [] => none
  | b :: r =>
    if b < 128 then some (b, r)
    else if b = 128 ∨ 132 < b then none
    else
      let ds := r.take (b - 128)
      if ds.length ≠ b - 128 ∨ ds.head? = some 0 ∨ ds.any (256 ≤ ·) then none
      else if valB 256 ds < 128 then none
      else some (valB 256 ds, r.drop (b - 128))

/-- Identifier and length octets, then the contents: `(tag, contents, rest)`. -/
def header : List Nat → Option (Nat × List Nat × List Nat)
  | [] => none
  | t :: r =>
    if t % 32 = 31 then none else
    match readLen r with
    | none => none
    | some (n, r') =>
      let c := r'.take n
      if c.length ≠ n then none else some (t, c, r'.drop n)

/-- All values in `s`, one after the other, until `s` is used up. -/
def items : Nat → List Nat → Option (List Value)
  | 0, _ => none
  | _ + 1, [] => some []
  | f + 1, s@(_ :: _) =>
    match header s with
    | none => none
    | some (t, c, rest) =>
      match (if t / 32 % 2 = 0 then some (Value.prim t c) else (items f c).map (Value.cons t)) with
      | none => none
      | some v => (items f rest).map (v :: ·)

/-- One value at the start of `s`, and what follows it. -/
def parse (s : List Nat) : Option (Value × List Nat) :=
  match header s with
  | none => none
  | some (t, c, rest) =>
    if t / 32 % 2 = 0 then some (.prim t c, rest)
    else (items (c.length + 1) c).map (fun vs => (.cons t vs, rest))

/-- Exactly one value: trailing octets are refused. -/
def decode (s : List Nat) : Option Value :=
  match parse s with
  | some (v, []) => some v
  | _ => none

/-- The octets of a `ByteArray`. -/
def octets (b : ByteArray) : List Nat := b.data.toList.map (·.toNat)

/-- Octets back into a `ByteArray`. -/
def toBytes (l : List Nat) : ByteArray := ⟨(l.map (·.toUInt8)).toArray⟩

/-! ## Universal types -/

def asBool : Value → Option Bool
  | .prim 1 [255] => some true
  | .prim 1 [0] => some false
  | _ => none

/-- Two's-complement value of octets (§8.3.3). -/
def twos : List Nat → Int
  | [] => 0
  | b :: r => if b < 128 then (valB 256 (b :: r) : Int) else (valB 256 (b :: r) : Int) - 256 ^ (r.length + 1)

/-- §8.3.2: the first octet and bit 8 of the second are not all zero and not all one. -/
def intMinimal : List Nat → Bool
  | [] => false
  | [_] => true
  | b0 :: b1 :: _ => !(b0 = 0 && b1 < 128) && !(b0 = 255 && 128 ≤ b1)

def intOf (c : List Nat) : Option Int :=
  if intMinimal c && c.all (· < 256) then some (twos c) else none

def asInt : Value → Option Int
  | .prim 2 c => intOf c
  | _ => none

/-- A non-negative INTEGER. -/
def asNat (v : Value) : Option Nat :=
  match asInt v with
  | some i => if 0 ≤ i then some i.toNat else none
  | none => none

def bitsOk (u : Nat) (bs : List Nat) : Bool :=
  u < 8 && (bs.isEmpty → u = 0) && (bs.getLast?.getD 0) % 2 ^ u = 0

def asBits : Value → Option BitStr
  | .prim 3 (u :: bs) => if bitsOk u bs then some ⟨u, bs⟩ else none
  | _ => none

def asOct : Value → Option (List Nat)
  | .prim 4 c => some c
  | _ => none

def asNull : Value → Option Unit
  | .prim 5 [] => some ()
  | _ => none

/-- OID subidentifiers (§8.19.2): `acc` is the value read so far of the current one, `start`
    says that the next octet begins a new one (and so must not be `0x80`). -/
def subids : List Nat → Nat → Bool → Option (List Nat)
  | [], _, start => if start then some [] else none
  | b :: r, acc, start =>
    if 256 ≤ b ∨ (start ∧ b = 128) then none
    else if b < 128 then (subids r 0 true).map ((acc * 128 + b) :: ·)
    else subids r (acc * 128 + (b - 128)) false

/-- The first subidentifier `s` is `40·x + y` (§8.19.4). -/
def firstArcs (s : Nat) : List Nat :=
  if s < 40 then [0, s] else if s < 80 then [1, s - 40] else [2, s - 80]

def oidOf (c : List Nat) : Option (List Nat) :=
  match subids c 0 true with
  | some (s :: rest) => some (firstArcs s ++ rest)
  | _ => none

def asOid : Value → Option (List Nat)
  | .prim 6 c => oidOf c
  | _ => none

/-! ## Time -/

def digit? (c : Nat) : Option Nat := if 48 ≤ c ∧ c ≤ 57 then some (c - 48) else none

def num2 (a b : Nat) : Option Nat := do
  let x ← digit? a; let y ← digit? b; pure (10 * x + y)

def mkTime (g : Bool) (y mo d h mi s : Nat) : Option Time :=
  let t : Time := ⟨g, y, mo, d, h, mi, s⟩
  if 1 ≤ mo ∧ mo ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysIn y mo ∧ h < 24 ∧ mi < 60 ∧ s < 60 then some t else none

def asTime : Value → Option Time
  | .prim 0x17 [y1, y2, m1, m2, d1, d2, h1, h2, i1, i2, s1, s2, 90] =>
    match num2 y1 y2, num2 m1 m2, num2 d1 d2, num2 h1 h2, num2 i1 i2, num2 s1 s2 with
    | some yy, some mo, some d, some h, some mi, some s =>
      mkTime false (if 50 ≤ yy then 1900 + yy else 2000 + yy) mo d h mi s
    | _, _, _, _, _, _ => none
  | .prim 0x18 [y1, y2, y3, y4, m1, m2, d1, d2, h1, h2, i1, i2, s1, s2, 90] =>
    match num2 y1 y2, num2 y3 y4, num2 m1 m2, num2 d1 d2, num2 h1 h2, num2 i1 i2, num2 s1 s2 with
    | some yh, some yl, some mo, some d, some h, some mi, some s =>
      mkTime true (100 * yh + yl) mo d h mi s
    | _, _, _, _, _, _, _ => none
  | _ => none

end LeanTLS.Der
