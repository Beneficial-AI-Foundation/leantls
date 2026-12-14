import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Correctness: The lbrowse text browser reads web pages correctly

Primary specs (shown on veriapps.org; `specs.csv` is generated from these docstrings).
Each is the conjunction of the secondary specs it rests on; the proof of the same name is
in `SRC/LEAN/PROOFS/LeanTLSProofs/Correctness/Browser.lean`.
-/

namespace LeanTLSSpec

/--PRIMARY SPEC
When a web server sends a page in chunked form, lbrowse's decoder returns exactly the data that
was split into chunks, for any list of non-empty chunks.
-/
def chunked_decoding_inverts_encoding : Prop :=
  LeanBrowse.BrowserSpec.chunked_decode_encode

end LeanTLSSpec
