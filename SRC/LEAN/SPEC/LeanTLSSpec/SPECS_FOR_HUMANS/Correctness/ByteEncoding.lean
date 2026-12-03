import CODE.LeanTLS
import CODE.LeanBrowse
/-!
# Correctness: Byte encoding

Writing a number as bytes and reading it back gives the same number.
-/

namespace LeanTLSSpec

open LeanTLS in
/--PRIMARY SPEC
Writing a number below 65536 as two bytes and reading them back gives the same number.
-/
def rd16_be16 : Prop :=
  ∀ (x : Nat) (h : x < 65536),
    rd16 (be16 x) 0 = x

end LeanTLSSpec
