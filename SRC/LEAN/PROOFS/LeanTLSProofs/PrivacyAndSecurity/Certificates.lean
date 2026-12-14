import LeanTLSSpec.SPECS_FOR_HUMANS.«Privacy & Security».Certificates
import LeanTLSProofs.Secondary.Rfc9846
import LeanTLSProofs.Secondary.ServerSide
import LeanTLSProofs.Secondary.Engine
import LeanTLSProofs.Secondary.Primitives
import LeanTLSProofs.Secondary.ConstantTime
import LeanTLSProofs.Secondary.Rfc9846Changes
import LeanTLSProofs.Secondary.Mathematics
import LeanTLSProofs.Secondary.Browser
/-!
# Proofs: Privacy & Security / Certificates

Each primary spec is the conjunction of secondary specs, each proved by the requirement
theorem of the same name.
-/

namespace LeanTLSProofs

theorem accepted_chain_leads_to_trusted_root : LeanTLSSpec.accepted_chain_leads_to_trusted_root := by
  unfold LeanTLSSpec.accepted_chain_leads_to_trusted_root
  exact ⟨LeanTLS.Requirements.Proofs.T40_path,
    LeanTLS.Requirements.Proofs.T66_names,
    LeanTLS.Requirements.Proofs.T84_any_order,
    LeanTLS.Requirements.Proofs.T54_x509v3⟩

theorem certificate_signatures_are_valid : LeanTLSSpec.certificate_signatures_are_valid := by
  unfold LeanTLSSpec.certificate_signatures_are_valid
  exact ⟨LeanTLS.Requirements.Proofs.T68_cert_signatures,
    LeanTLS.Requirements.Proofs.T41_sig_algs,
    LeanTLS.Requirements.Proofs.T44_client_verifies⟩

theorem certificates_are_read_strictly : LeanTLSSpec.certificates_are_read_strictly := by
  unfold LeanTLSSpec.certificates_are_read_strictly
  exact ⟨LeanTLS.Requirements.Proofs.T35_der,
    LeanTLS.Requirements.Proofs.T36_certificate,
    LeanTLS.Requirements.Proofs.T37_extensions,
    LeanTLS.Requirements.Proofs.T38_keys⟩

end LeanTLSProofs
