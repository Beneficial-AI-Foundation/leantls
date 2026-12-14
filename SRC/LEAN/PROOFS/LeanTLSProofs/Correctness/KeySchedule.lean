import LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.KeySchedule
import LeanTLSProofs.Secondary.Rfc9846
import LeanTLSProofs.Secondary.ServerSide
import LeanTLSProofs.Secondary.Engine
import LeanTLSProofs.Secondary.Primitives
import LeanTLSProofs.Secondary.ConstantTime
import LeanTLSProofs.Secondary.Rfc9846Changes
import LeanTLSProofs.Secondary.Mathematics
import LeanTLSProofs.Secondary.Browser
/-!
# Proofs: Correctness / KeySchedule

Each primary spec is the conjunction of secondary specs, each proved by the requirement
theorem of the same name.
-/

namespace LeanTLSProofs

theorem key_schedule_follows_rfc : LeanTLSSpec.key_schedule_follows_rfc := by
  unfold LeanTLSSpec.key_schedule_follows_rfc
  exact ⟨LeanTLS.Requirements.Proofs.T10_hkdfLabel,
    LeanTLS.Requirements.Proofs.T11_key_schedule,
    LeanTLS.Requirements.Proofs.T77_hmac_hkdf⟩

end LeanTLSProofs
