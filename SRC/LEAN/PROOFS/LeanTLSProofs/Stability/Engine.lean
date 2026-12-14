import LeanTLSSpec.SPECS_FOR_HUMANS.Stability.Engine
import LeanTLSProofs.Secondary.Rfc9846
import LeanTLSProofs.Secondary.ServerSide
import LeanTLSProofs.Secondary.Engine
import LeanTLSProofs.Secondary.Primitives
import LeanTLSProofs.Secondary.ConstantTime
import LeanTLSProofs.Secondary.Rfc9846Changes
import LeanTLSProofs.Secondary.Mathematics
import LeanTLSProofs.Secondary.Browser
/-!
# Proofs: Stability / Engine

Each primary spec is the conjunction of secondary specs, each proved by the requirement
theorem of the same name.
-/

namespace LeanTLSProofs

theorem one_engine_and_no_state_between_connections : LeanTLSSpec.one_engine_and_no_state_between_connections := by
  unfold LeanTLSSpec.one_engine_and_no_state_between_connections
  exact LeanTLS.Requirements.Proofs.T28_engine

end LeanTLSProofs
