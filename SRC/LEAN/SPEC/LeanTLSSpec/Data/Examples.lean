import CODE.LeanBrowse.Http
import CODE.LeanBrowse.Html
/-!
# Data for the known-answer checks: Examples

Inputs of the browser examples (URL, chunked coding, HTTP responses, HTML rendering).
The examples themselves are in `PROOF/LeanTLSProofs/Vectors/Examples.lean`; they are checked with
`native_decide` (they work on `String`s, which the kernel does not evaluate), so they trust Lean's
compiler and are tests, not specs.
-/
namespace LeanBrowse.Spec
open LeanBrowse

/-! ## URLs -/

def base : Url := { scheme := "https", host := "x.org", port := 443, path := "/a/d/e?old" }

end LeanBrowse.Spec
