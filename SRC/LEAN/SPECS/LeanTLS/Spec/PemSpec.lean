/-!
# Base64 (RFC 4648 §4) and PEM (RFC 7468) — the specification

This file is the *specification* side only: an encoder, written from the RFCs, with no
reference to the decoder in `LeanTLS.Pem`. `LeanTLS.Spec.PemProps` proves that the decoder
accepts exactly what this encoder produces.

**Base64** (RFC 4648 §4): every 3 octets become 4 characters of the alphabet (Table 1); a final
group of 1 or 2 octets becomes 2 or 3 characters followed by `==` or `=` (§4, cases (2) and
(3)), the unused low bits of the last character being zero (§3.5, canonical encoding). No line
breaks, no other characters (§3.3: non-alphabet characters are rejected).

**PEM** (RFC 7468): a file is a sequence of lines. A *block* (§2, §3 `stricttextualmsg`) is
```
-----BEGIN label-----
base64 of the contents, 64 characters per line, last line 1..64 characters
-----END label-----
```
with the same label on both boundary lines, no whitespace anywhere on these lines, and non-empty
contents. Every other line is *explanatory text* (§5.2), allowed only if it does not contain
`-----`: anything that looks like an encapsulation boundary outside a well-formed block makes the
whole file invalid, so a damaged block is never skipped. Lines end with LF or CR LF; the last line
may have no line ending.
-/
namespace LeanTLS.Spec.Pem

/-! ## Base64 (RFC 4648 §4) -/

/-- RFC 4648 Table 1: the base64 alphabet, value `0` to `63`: `A`–`Z`, `a`–`z`, `0`–`9`, `+`,
`/` (ASCII). -/
def alphabet : List UInt8 :=
  (List.range 26).map (fun i => (65 + i).toUInt8) ++ (List.range 26).map (fun i => (97 + i).toUInt8) ++
    (List.range 10).map (fun i => (48 + i).toUInt8) ++ [43, 47]

/-- The character of a 6-bit value. -/
def enc (n : Nat) : UInt8 := alphabet.getD n 0

/-- `=`, the pad character (§3.2). -/
def pad : UInt8 := 61

/-- RFC 4648 §4: groups of 24 bits → 4 characters; a final 8-bit group → 2 characters and
`==`, a final 16-bit group → 3 characters and `=`; the bits after the data are zero. -/
def encode : List UInt8 → List UInt8
  | [] => []
  | [x] => [enc (x.toNat / 4), enc (x.toNat % 4 * 16), pad, pad]
  | [x, y] => [enc (x.toNat / 4), enc (x.toNat % 4 * 16 + y.toNat / 16), enc (y.toNat % 16 * 4), pad]
  | x :: y :: z :: r =>
    enc (x.toNat / 4) :: enc (x.toNat % 4 * 16 + y.toNat / 16) ::
      enc (y.toNat % 16 * 4 + z.toNat / 64) :: enc (z.toNat % 64) :: encode r

/-! ## Lines -/

/-- Lines of at most 64 characters, all but the last exactly 64 (RFC 7468 §3,
`*base64fullline strictbase64finl`). -/
def chunks64 (l : List UInt8) : List (List UInt8) :=
  if l = [] then [] else l.take 64 :: chunks64 (l.drop 64)
termination_by l.length
decreasing_by simp only [List.length_drop]; have : l.length ≠ 0 := by simpa using ‹¬ l = []›
              omega

/-- `-----` -/
def dashes : List UInt8 := [45, 45, 45, 45, 45]

/-- `-----BEGIN label-----` (RFC 7468 §2, `preeb`). -/
def beginLine (label : List UInt8) : List UInt8 :=
  dashes ++ [66, 69, 71, 73, 78, 32] ++ label ++ dashes

/-- `-----END label-----` (RFC 7468 §2, `posteb`). -/
def endLine (label : List UInt8) : List UInt8 :=
  dashes ++ [69, 78, 68, 32] ++ label ++ dashes

/-- RFC 7468 §3 `labelchar`: a printable character other than `-`. -/
def LabelChar (c : UInt8) : Prop := (0x21 ≤ c ∧ c ≤ 0x2C) ∨ (0x2E ≤ c ∧ c ≤ 0x7E)

/-- RFC 7468 §3 `label = [ labelchar *( ["-" / SP] labelchar ) ]`, written out: empty, or
printable characters (`0x20..0x7E`) that start and end with a `labelchar`, with no two
non-`labelchar`s (`-` or space) next to each other. -/
def LabelWF (lab : List UInt8) : Prop :=
  (∀ c ∈ lab, 0x20 ≤ c ∧ c ≤ 0x7E) ∧ (∀ c, lab.head? = some c → LabelChar c) ∧
  (∀ c, lab.getLast? = some c → LabelChar c) ∧ (∀ a b, [a, b] <:+: lab → LabelChar a ∨ LabelChar b)

/-- One piece of a PEM file: a line of explanatory text, or a block with its label and its
(decoded) contents. -/
inductive Seg where
  | text (line : List UInt8)
  | block (label body : List UInt8)

/-- The lines of a piece (without line endings). -/
def Seg.lines : Seg → List (List UInt8)
  | .text l => [l]
  | .block lab b => beginLine lab :: (chunks64 (encode b) ++ [endLine lab])

/-- Text lines do not contain `-----`; blocks have a valid label and non-empty contents. -/
def Seg.WF : Seg → Prop
  | .text l => ¬ dashes <:+: l
  | .block lab b => LabelWF lab ∧ b ≠ []

/-- The blocks of a file, in order: `(label, contents)`. -/
def blocksOf : List Seg → List (List UInt8 × List UInt8)
  | [] => []
  | .text _ :: r => blocksOf r
  | .block lab b :: r => (lab, b) :: blocksOf r

/-- Lines separated by LF. -/
def joinLF : List (List UInt8) → List UInt8
  | [] => []
  | [l] => l
  | l :: ls => l ++ 10 :: joinLF ls

end LeanTLS.Spec.Pem
