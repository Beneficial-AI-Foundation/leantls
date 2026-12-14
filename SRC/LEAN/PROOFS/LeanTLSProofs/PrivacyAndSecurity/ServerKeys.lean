import LeanTLSSpec.SPECS_FOR_HUMANS.«Privacy & Security».ServerKeys
import LeanTLSProofs.Secondary.Rfc9846
import LeanTLSProofs.Secondary.ServerSide
import LeanTLSProofs.Secondary.Engine
import LeanTLSProofs.Secondary.Primitives
import LeanTLSProofs.Secondary.ConstantTime
import LeanTLSProofs.Secondary.Rfc9846Changes
import LeanTLSProofs.Secondary.Mathematics
import LeanTLSProofs.Secondary.Browser
/-!
# Proofs: Privacy & Security / ServerKeys

Each primary spec is the conjunction of secondary specs, each proved by the requirement
theorem of the same name.
-/

namespace LeanTLSProofs

theorem server_private_keys_are_checked_on_load : LeanTLSSpec.server_private_keys_are_checked_on_load := by
  unfold LeanTLSSpec.server_private_keys_are_checked_on_load
  exact ⟨LeanTLS.Requirements.Proofs.T67_private_keys,
    LeanTLS.Requirements.Proofs.T104_rsa_key,
    LeanTLS.Requirements.Proofs.T105_ec_key_digits,
    LeanTLS.Requirements.Proofs.T53_server_identity⟩

theorem server_uses_a_suitable_certificate : LeanTLSSpec.server_uses_a_suitable_certificate := by
  unfold LeanTLSSpec.server_uses_a_suitable_certificate
  exact ⟨LeanTLS.Requirements.Proofs.T43_server_identity,
    LeanTLS.Requirements.Proofs.T43_refuse,
    LeanTLS.Requirements.Proofs.T43_chain_info,
    LeanTLS.Requirements.Proofs.T47_certificates_sni⟩

end LeanTLSProofs
