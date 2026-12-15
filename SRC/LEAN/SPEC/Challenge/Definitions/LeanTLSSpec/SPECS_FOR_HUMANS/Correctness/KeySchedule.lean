import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Correctness: Keys are derived as RFC 9846 describes

Primary specs (shown on veriapps.org; `specs.csv` is generated from these docstrings).
Each is the conjunction of the secondary specs it rests on; the proof of the same name is
in `SRC/LEAN/PROOFS/LeanTLSProofs/Correctness/KeySchedule.lean`.
-/

namespace LeanTLSSpec

/--PRIMARY SPEC
Every key and secret of a connection is derived as RFC 9846 §7 prescribes: HKDF-Expand-Label
builds its label byte for byte as specified, the handshake, application and update secrets and
the Finished values follow the RFC formulas, and HMAC and HKDF match RFC 2104 and RFC 5869.
-/
def key_schedule_follows_rfc : Prop :=
  LeanTLS.Requirements.Spec.T10_hkdfLabel ∧
  LeanTLS.Requirements.Spec.T11_key_schedule ∧
  LeanTLS.Requirements.Spec.T77_hmac_hkdf

end LeanTLSSpec
