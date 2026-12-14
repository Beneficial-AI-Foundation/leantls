import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Correctness: Records are built as RFC 9846 describes

Primary specs (shown on veriapps.org; `specs.csv` is generated from these docstrings).
Each is the conjunction of the secondary specs it rests on; the proof of the same name is
in `SRC/LEAN/PROOFS/LeanTLSProofs/Correctness/RecordLayer.lean`.
-/

namespace LeanTLSSpec

/--PRIMARY SPEC
Every record either side sends is well-formed: a defined record type, the version field RFC 9846
requires, at most 2^14 bytes of content, no empty handshake or alert fragments, and a key change
only at a record boundary. Records are encrypted with AES-128-GCM or ChaCha20-Poly1305 as the
cipher suite says, with keys of the right length, and the receiving side's checks accept what
the sending side produced.
-/
def records_sent_are_well_formed : Prop :=
  LeanTLS.Requirements.Spec.T7_sent_length ∧
  LeanTLS.Requirements.Spec.T34_records ∧
  LeanTLS.Requirements.Spec.T46_fragments ∧
  LeanTLS.Requirements.Spec.T46_record_headers ∧
  LeanTLS.Requirements.Spec.T71_alignment ∧
  LeanTLS.Requirements.Spec.T6_plain_fragment ∧
  LeanTLS.Requirements.Spec.T52_record

end LeanTLSSpec
