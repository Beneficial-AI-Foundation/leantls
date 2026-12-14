import LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.Cryptography
import LeanTLSProofs.Secondary.Rfc9846
import LeanTLSProofs.Secondary.ServerSide
import LeanTLSProofs.Secondary.Engine
import LeanTLSProofs.Secondary.Primitives
import LeanTLSProofs.Secondary.ConstantTime
import LeanTLSProofs.Secondary.Rfc9846Changes
import LeanTLSProofs.Secondary.Mathematics
import LeanTLSProofs.Secondary.Browser
/-!
# Proofs: Correctness / Cryptography

Each primary spec is the conjunction of secondary specs, each proved by the requirement
theorem of the same name.
-/

namespace LeanTLSProofs

theorem sha2_is_fips_180_4 : LeanTLSSpec.sha2_is_fips_180_4 := by
  unfold LeanTLSSpec.sha2_is_fips_180_4
  exact LeanTLS.Requirements.Proofs.T62_sha2

theorem chacha20_poly1305_is_rfc_8439 : LeanTLSSpec.chacha20_poly1305_is_rfc_8439 := by
  unfold LeanTLSSpec.chacha20_poly1305_is_rfc_8439
  exact LeanTLS.Requirements.Proofs.T76_chacha_poly

theorem aes_128_gcm_decrypts_what_it_encrypts : LeanTLSSpec.aes_128_gcm_decrypts_what_it_encrypts := by
  unfold LeanTLSSpec.aes_128_gcm_decrypts_what_it_encrypts
  exact ⟨LeanTLS.Requirements.Proofs.T49_aes,
    LeanTLS.Requirements.Proofs.T50_gcm⟩

theorem x25519_is_rfc_7748 : LeanTLSSpec.x25519_is_rfc_7748 := by
  unfold LeanTLSSpec.x25519_is_rfc_7748
  exact LeanTLS.Requirements.Proofs.T78_x25519

theorem signature_checks_follow_the_standards : LeanTLSSpec.signature_checks_follow_the_standards := by
  unfold LeanTLSSpec.signature_checks_follow_the_standards
  exact ⟨LeanTLS.Requirements.Proofs.T63_rsa_verify,
    LeanTLS.Requirements.Proofs.T64_ecdsa⟩

theorem server_signatures_verify : LeanTLSSpec.server_signatures_verify := by
  unfold LeanTLSSpec.server_signatures_verify
  exact ⟨LeanTLSMath.Requirements.Proofs.T82_ecdsa_sign,
    LeanTLSMath.Requirements.Proofs.T82_digits,
    LeanTLSMath.Requirements.Proofs.T83_pss_sign⟩

theorem p521_group_order_is_prime : LeanTLSSpec.p521_group_order_is_prime := by
  unfold LeanTLSSpec.p521_group_order_is_prime
  exact LeanTLSMath.Requirements.Proofs.T81_orders

theorem pem_files_are_read_as_rfc_7468 : LeanTLSSpec.pem_files_are_read_as_rfc_7468 := by
  unfold LeanTLSSpec.pem_files_are_read_as_rfc_7468
  exact LeanTLS.Requirements.Proofs.T65_pem

end LeanTLSProofs
