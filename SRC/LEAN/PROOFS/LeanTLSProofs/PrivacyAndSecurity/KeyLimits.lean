import LeanTLSSpec.SPECS_FOR_HUMANS.«Privacy & Security».KeyLimits
import LeanTLSProofs.Secondary.Rfc9846
import LeanTLSProofs.Secondary.ServerSide
import LeanTLSProofs.Secondary.Engine
import LeanTLSProofs.Secondary.Primitives
import LeanTLSProofs.Secondary.ConstantTime
import LeanTLSProofs.Secondary.Rfc9846Changes
import LeanTLSProofs.Secondary.Mathematics
import LeanTLSProofs.Secondary.Browser
/-!
# Proofs: Privacy & Security / KeyLimits

Each primary spec is the conjunction of secondary specs, each proved by the requirement
theorem of the same name.
-/

namespace LeanTLSProofs

theorem keys_are_changed_before_their_limits : LeanTLSSpec.keys_are_changed_before_their_limits := by
  unfold LeanTLSSpec.keys_are_changed_before_their_limits
  exact ⟨LeanTLS.Requirements.Proofs.T96_key_usage,
    LeanTLS.Requirements.Proofs.T97_key_update_limits⟩

theorem key_update_changes_keys_in_step : LeanTLSSpec.key_update_changes_keys_in_step := by
  unfold LeanTLSSpec.key_update_changes_keys_in_step
  exact ⟨LeanTLS.Requirements.Proofs.T32_key_update,
    LeanTLS.Requirements.Proofs.T85_read_keys,
    LeanTLS.Requirements.Proofs.T20_post_handshake⟩

end LeanTLSProofs
