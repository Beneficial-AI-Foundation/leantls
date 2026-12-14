import LeanTLSSpec.SPECS_FOR_HUMANS.«Privacy & Security».ServerAuthentication
import LeanTLSProofs.Secondary.Rfc9846
import LeanTLSProofs.Secondary.ServerSide
import LeanTLSProofs.Secondary.Engine
import LeanTLSProofs.Secondary.Primitives
import LeanTLSProofs.Secondary.ConstantTime
import LeanTLSProofs.Secondary.Rfc9846Changes
import LeanTLSProofs.Secondary.Mathematics
import LeanTLSProofs.Secondary.Browser
/-!
# Proofs: Privacy & Security / ServerAuthentication

Each primary spec is the conjunction of secondary specs, each proved by the requirement
theorem of the same name.
-/

namespace LeanTLSProofs

theorem client_connects_only_to_authenticated_server : LeanTLSSpec.client_connects_only_to_authenticated_server := by
  unfold LeanTLSSpec.client_connects_only_to_authenticated_server
  exact ⟨LeanTLS.Requirements.Proofs.T73_client_connected,
    LeanTLS.Requirements.Proofs.T73_encrypted_extensions,
    LeanTLS.Requirements.Proofs.T15_order,
    LeanTLS.Requirements.Proofs.T15_unexpected,
    LeanTLS.Requirements.Proofs.T15_flight,
    LeanTLS.Requirements.Proofs.T16_finished,
    LeanTLS.Requirements.Proofs.T17_certificate_verify,
    LeanTLS.Requirements.Proofs.T41b_bad_certificate⟩

theorem only_tls13_is_negotiated : LeanTLSSpec.only_tls13_is_negotiated := by
  unfold LeanTLSSpec.only_tls13_is_negotiated
  exact ⟨LeanTLS.Requirements.Proofs.T13_downgrade,
    LeanTLS.Requirements.Proofs.T13_tls12,
    LeanTLS.Requirements.Proofs.T13_ssl3,
    LeanTLS.Requirements.Proofs.T94_versions⟩

end LeanTLSProofs
