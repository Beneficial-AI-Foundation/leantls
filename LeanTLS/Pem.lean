/-!
# PEM files (RFC 7468) and base64 (RFC 4648 §4): the strict decoder

The code that runs. It is written separately from the specification (`LeanTLS.Spec.PemSpec`, an
encoder), and `LeanTLS.Spec.PemProps` proves that the two agree:
* `decode s = some b ↔ s = Spec.Pem.encode b`: canonical padded base64, nothing else (no
  whitespace, `=` only at the end, unused bits zero);
* `parse f = some bs` exactly when the file's lines are explanatory text lines without `-----`
  and well-formed blocks (`-----BEGIN L-----`, base64 lines of 64 characters, the last one
  1..64, `-----END L-----`), and `bs` is the list of `(label, contents)` of the blocks, in order.

Line endings: LF or CR LF (a CR right before the LF, or at the end of the file, is dropped).
A damaged block, a boundary line with whitespace or with a different END label, or any line
containing `-----` outside a block makes the whole file invalid (`none`); nothing is skipped.
-/
namespace LeanTLS.Pem

/-! ## Base64 -/

/-- Value of a base64 character (RFC 4648 Table 1); `none` for anything else, `=` included. -/
def val (c : UInt8) : Option Nat :=
  if 65 ≤ c ∧ c ≤ 90 then some (c.toNat - 65)
  else if 97 ≤ c ∧ c ≤ 122 then some (c.toNat - 71)
  else if 48 ≤ c ∧ c ≤ 57 then some (c.toNat + 4)
  else if c = 43 then some 62 else if c = 47 then some 63 else none

def byte (n : Nat) : UInt8 := n.toUInt8

/-- Four characters with no padding: three octets. -/
def quad (a b c d : UInt8) : Option (List UInt8) :=
  match val a, val b, val c, val d with
  | some x, some y, some z, some w =>
    some [byte (x * 4 + y / 16), byte (y % 16 * 16 + z / 4), byte (z % 4 * 64 + w)]
  | _, _, _, _ => none

/-- The last four characters: `xxxx`, `xxx=` or `xx==`, with zero unused bits. -/
def lastQuad (a b c d : UInt8) : Option (List UInt8) :=
  match val a, val b with
  | some x, some y =>
    if c = 61 then
      if d = 61 ∧ y % 16 = 0 then some [byte (x * 4 + y / 16)] else none
    else match val c with
      | none => none
      | some z =>
        if d = 61 then
          if z % 4 = 0 then some [byte (x * 4 + y / 16), byte (y % 16 * 16 + z / 4)] else none
        else quad a b c d
  | _, _ => none

/-- Strict base64 decoding: groups of four characters, padding only in the last group. -/
def decode : List UInt8 → Option (List UInt8)
  | a :: b :: c :: d :: r =>
    if r = [] then lastQuad a b c d
    else match quad a b c d, decode r with
      | some x, some y => some (x ++ y)
      | _, _ => none
  | [] => some []
  | _ => none

/-! ## Lines -/

/-- Split at LF (tail-recursive: trust stores have hundreds of kilobytes). -/
def splitLF.go : List UInt8 → List UInt8 → List (List UInt8) → List (List UInt8)
  | [], cur, acc => (cur.reverse :: acc).reverse
  | c :: r, cur, acc => if c = 10 then go r [] (cur.reverse :: acc) else go r (c :: cur) acc

def splitLF (s : List UInt8) : List (List UInt8) := splitLF.go s [] []

/-- Drop a final CR. -/
def stripCR (l : List UInt8) : List UInt8 :=
  if l.getLast? = some 13 then l.dropLast else l

/-- Does the line contain `-----`? -/
def hasDashes : List UInt8 → Bool
  | [] => false
  | c :: r => [45, 45, 45, 45, 45].isPrefixOf (c :: r) || hasDashes r

def isLabelChar (c : UInt8) : Bool := (0x21 ≤ c && c ≤ 0x2C) || (0x2E ≤ c && c ≤ 0x7E)

def noSepPair : List UInt8 → Bool
  | a :: b :: r => (isLabelChar a || isLabelChar b) && noSepPair (b :: r)
  | _ => true

/-- RFC 7468 §3 label. -/
def labelOk (lab : List UInt8) : Bool :=
  lab.all (fun c => 0x20 ≤ c && c ≤ 0x7E) && lab.head?.all isLabelChar &&
    lab.getLast?.all isLabelChar && noSepPair lab

/-- The label of a `-----BEGIN label-----` line. -/
def beginLabel? : List UInt8 → Option (List UInt8)
  | 45 :: 45 :: 45 :: 45 :: 45 :: 66 :: 69 :: 71 :: 73 :: 78 :: 32 :: rest =>
    match rest.reverse with
    | 45 :: 45 :: 45 :: 45 :: 45 :: rlab => if labelOk rlab.reverse then some rlab.reverse else none
    | _ => none
  | _ => none

def endLine (lab : List UInt8) : List UInt8 :=
  [45, 45, 45, 45, 45, 69, 78, 68, 32] ++ lab ++ [45, 45, 45, 45, 45]

/-- The lines up to the END line, and the lines after it. -/
def takeBody (lab : List UInt8) : List (List UInt8) → Option (List (List UInt8) × List (List UInt8))
  | [] => none
  | l :: r =>
    if l = endLine lab then some ([], r) else (takeBody lab r).map fun p => (l :: p.1, p.2)

theorem takeBody_length (lab : List UInt8) :
    ∀ (ls a r : List (List UInt8)), takeBody lab ls = some (a, r) → r.length < ls.length + 1
  | [], a, r, h => by simp [takeBody] at h
  | l :: ls, a, r, h => by
    unfold takeBody at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; simp only [List.length_cons]; omega
    · cases hb : takeBody lab ls with
      | none => rw [hb] at h; cases h
      | some p =>
        rw [hb] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨-, rfl⟩ := h
        have := takeBody_length lab ls p.1 p.2 hb
        simp only [List.length_cons]; omega

/-- Body lines: at least one, all of 64 characters but the last, which has 1..64. -/
def linesOk : List (List UInt8) → Bool
  | [] => false
  | [l] => 0 < l.length && l.length ≤ 64
  | l :: m :: r => l.length == 64 && linesOk (m :: r)

/-- The contents of a block from its body lines. -/
def bodyOf (ls : List (List UInt8)) : Option (List UInt8) :=
  if linesOk ls then decode ls.flatten else none

/-- The blocks of a list of lines, `(label, contents)`, in order. -/
def parseLines : List (List UInt8) → Option (List (List UInt8 × List UInt8))
  | [] => some []
  | l :: r =>
    match beginLabel? l with
    | some lab =>
      match h : takeBody lab r with
      | some (body, r') =>
        have := takeBody_length lab r body r' h
        match bodyOf body, parseLines r' with
        | some b, some bs => some ((lab, b) :: bs)
        | _, _ => none
      | none => none
    | none => if hasDashes l then none else parseLines r
termination_by ls => ls.length

/-- The blocks of a PEM file, `(label, contents)`, in order; `none` if the file is not valid. -/
def parse (s : List UInt8) : Option (List (List UInt8 × List UInt8)) :=
  parseLines ((splitLF s).map stripCR)

/-- The contents of the blocks with label `label`, as byte arrays; `none` if the file is not
valid. -/
def blocksWith (label : String) (pem : String) : Option (List ByteArray) :=
  (parse pem.toUTF8.toList).map fun bs =>
    (bs.filter (·.1 == label.toUTF8.toList)).map fun p => ⟨p.2.toArray⟩

end LeanTLS.Pem
