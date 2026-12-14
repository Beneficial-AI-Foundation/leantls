import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Stability: The proved code is the code that runs

Primary specs (shown on veriapps.org; `specs.csv` is generated from these docstrings).
Each is the conjunction of the secondary specs it rests on; the proof of the same name is
in `SRC/LEAN/PROOFS/LeanTLSProofs/Stability/Engine.lean`.
-/

namespace LeanTLSSpec

/--PRIMARY SPEC
Writing, KeyUpdate and closing on a real connection run exactly the engine programs the proofs
are about, with real socket operations plugged in, and the model the proofs use runs the same
programs with simulated ones. The client and server handshakes start from an empty state, so
nothing from an earlier connection can change their result.
-/
def one_engine_and_no_state_between_connections : Prop :=
  LeanTLS.Requirements.Spec.T28_engine

end LeanTLSSpec
