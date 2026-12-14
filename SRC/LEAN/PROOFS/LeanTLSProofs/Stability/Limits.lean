import LeanTLSSpec.SPECS_FOR_HUMANS.Stability.Limits
import LeanTLSProofs.Secondary.Rfc9846
import LeanTLSProofs.Secondary.ServerSide
import LeanTLSProofs.Secondary.Engine
import LeanTLSProofs.Secondary.Primitives
import LeanTLSProofs.Secondary.ConstantTime
import LeanTLSProofs.Secondary.Rfc9846Changes
import LeanTLSProofs.Secondary.Mathematics
import LeanTLSProofs.Secondary.Browser
/-!
# Proofs: Stability / Limits

Each primary spec is the conjunction of secondary specs, each proved by the requirement
theorem of the same name.
-/

namespace LeanTLSProofs

theorem certificate_checking_work_is_bounded : LeanTLSSpec.certificate_checking_work_is_bounded := by
  unfold LeanTLSSpec.certificate_checking_work_is_bounded
  exact LeanTLS.Requirements.Proofs.T40b_work

end LeanTLSProofs
