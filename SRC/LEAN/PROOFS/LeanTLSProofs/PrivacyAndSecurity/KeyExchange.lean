import LeanTLSSpec.SPECS_FOR_HUMANS.«Privacy & Security».KeyExchange
import LeanTLSProofs.Secondary.Rfc9846
import LeanTLSProofs.Secondary.ServerSide
import LeanTLSProofs.Secondary.Engine
import LeanTLSProofs.Secondary.Primitives
import LeanTLSProofs.Secondary.ConstantTime
import LeanTLSProofs.Secondary.Rfc9846Changes
import LeanTLSProofs.Secondary.Mathematics
import LeanTLSProofs.Secondary.Browser
/-!
# Proofs: Privacy & Security / KeyExchange

Each primary spec is the conjunction of secondary specs, each proved by the requirement
theorem of the same name.
-/

namespace LeanTLSProofs

theorem peer_key_shares_are_checked : LeanTLSSpec.peer_key_shares_are_checked := by
  unfold LeanTLSSpec.peer_key_shares_are_checked
  exact ⟨LeanTLS.Requirements.Proofs.T21_x25519,
    LeanTLS.Requirements.Proofs.T39_ec_points,
    LeanTLS.Requirements.Proofs.T79_ecdh_p256,
    LeanTLS.Requirements.Proofs.T79_digits⟩

theorem randomness_is_fresh_and_key_shares_are_not_reused : LeanTLSSpec.randomness_is_fresh_and_key_shares_are_not_reused := by
  unfold LeanTLSSpec.randomness_is_fresh_and_key_shares_are_not_reused
  exact ⟨LeanTLS.Requirements.Proofs.T30_random,
    LeanTLS.Requirements.Proofs.T93_key_shares⟩

end LeanTLSProofs
