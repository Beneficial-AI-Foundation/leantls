import LeanTLSSpec.SPECS_FOR_HUMANS.«Privacy & Security».Encryption
import LeanTLSProofs.Secondary.Rfc9846
import LeanTLSProofs.Secondary.ServerSide
import LeanTLSProofs.Secondary.Engine
import LeanTLSProofs.Secondary.Primitives
import LeanTLSProofs.Secondary.ConstantTime
import LeanTLSProofs.Secondary.Rfc9846Changes
import LeanTLSProofs.Secondary.Mathematics
import LeanTLSProofs.Secondary.Browser
/-!
# Proofs: Privacy & Security / Encryption

Each primary spec is the conjunction of secondary specs, each proved by the requirement
theorem of the same name.
-/

namespace LeanTLSProofs

theorem sent_data_is_encrypted : LeanTLSSpec.sent_data_is_encrypted := by
  unfold LeanTLSSpec.sent_data_is_encrypted
  exact ⟨LeanTLS.Requirements.Proofs.T46_app_data,
    LeanTLS.Requirements.Proofs.T7_record_format,
    LeanTLS.Requirements.Proofs.T7_alert_sealed,
    LeanTLS.Requirements.Proofs.T7_alert_sealed_user_canceled⟩

theorem received_data_is_authenticated : LeanTLSSpec.received_data_is_authenticated := by
  unfold LeanTLSSpec.received_data_is_authenticated
  exact ⟨LeanTLS.Requirements.Proofs.T4_bad_record_mac,
    LeanTLS.Requirements.Proofs.T4_released_only_if_authentic,
    LeanTLS.Requirements.Proofs.T9_data,
    LeanTLS.Requirements.Proofs.T9_bad_record_mac,
    LeanTLS.Requirements.Proofs.T5_inner_plaintext,
    LeanTLS.Requirements.Proofs.T5_all_zero,
    LeanTLS.Requirements.Proofs.T5_too_long⟩

theorem nonces_are_never_reused : LeanTLSSpec.nonces_are_never_reused := by
  unfold LeanTLSSpec.nonces_are_never_reused
  exact ⟨LeanTLS.Requirements.Proofs.T1_nonce,
    LeanTLS.Requirements.Proofs.T2_ofSecret,
    LeanTLS.Requirements.Proofs.T2_seal,
    LeanTLS.Requirements.Proofs.T2_seal_none,
    LeanTLS.Requirements.Proofs.T2_open,
    LeanTLS.Requirements.Proofs.T2_writes,
    LeanTLS.Requirements.Proofs.T2_no_nonce_reuse,
    LeanTLS.Requirements.Proofs.T31_seal_inv⟩

end LeanTLSProofs
