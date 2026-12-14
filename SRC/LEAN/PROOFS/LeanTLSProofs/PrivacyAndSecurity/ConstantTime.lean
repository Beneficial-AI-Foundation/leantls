import LeanTLSSpec.SPECS_FOR_HUMANS.«Privacy & Security».ConstantTime
import LeanTLSProofs.Secondary.Rfc9846
import LeanTLSProofs.Secondary.ServerSide
import LeanTLSProofs.Secondary.Engine
import LeanTLSProofs.Secondary.Primitives
import LeanTLSProofs.Secondary.ConstantTime
import LeanTLSProofs.Secondary.Rfc9846Changes
import LeanTLSProofs.Secondary.Mathematics
import LeanTLSProofs.Secondary.Browser
/-!
# Proofs: Privacy & Security / ConstantTime

Each primary spec is the conjunction of secondary specs, each proved by the requirement
theorem of the same name.
-/

namespace LeanTLSProofs

theorem secret_operations_do_not_depend_on_secrets : LeanTLSSpec.secret_operations_do_not_depend_on_secrets := by
  unfold LeanTLSSpec.secret_operations_do_not_depend_on_secrets
  exact ⟨LeanTLS.Requirements.Proofs.T59_aead_trace,
    LeanTLS.Requirements.Proofs.T60_ecc_trace,
    LeanTLS.Requirements.Proofs.T61_rsa_trace,
    LeanTLS.Requirements.Proofs.T86_field,
    LeanTLS.Requirements.Proofs.T87_complete,
    LeanTLS.Requirements.Proofs.T88_x25519,
    LeanTLS.Requirements.Proofs.T89_p256,
    LeanTLS.Requirements.Proofs.T90_ecdsa,
    LeanTLS.Requirements.Proofs.T91_ticks,
    LeanTLS.Requirements.Proofs.T92_fixed_length⟩

end LeanTLSProofs
