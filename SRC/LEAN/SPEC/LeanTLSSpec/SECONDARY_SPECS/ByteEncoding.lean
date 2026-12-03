import CODE.LeanTLS
import CODE.LeanBrowse
/-!
# Secondary specs: Byte encoding

Specs that the proof of another spec uses (see `SPEC/DEPENDENCIES.md`). They are proved and checked
like the others, but are not listed on their own in `specs.csv`.
-/

namespace LeanTLSSpec

open LeanTLS in
/--SECONDARY SPEC
Writing a number below 16,777,216 as three bytes and reading them back gives the same number.
-/
def rd24_be24 : Prop :=
  ∀ (x : Nat) (h : x < 16777216),
    rd24 (be24 x) 0 = x

open LeanTLS in
/--SECONDARY SPEC
Writing a number below 256 as one byte and reading it back gives the same number.
-/
def rd8_u8 : Prop :=
  ∀ (x : Nat) (h : x < 256),
    rd8 (u8 x) 0 = x

end LeanTLSSpec
