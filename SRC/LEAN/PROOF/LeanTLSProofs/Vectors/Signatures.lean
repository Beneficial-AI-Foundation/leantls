import SPEC.LeanTLSSpec.Data.Signatures
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.EC
/-!
# Known-answer checks: `Signatures`

The theorems of the former `LeanTLS/Spec/Signatures.lean`; the data they are stated about is in
`SPEC/LeanTLSSpec/Data/Signatures.lean`.
-/

namespace LeanTLS.Spec.Signatures
open LeanTLS LeanTLS.EC

theorem p256_base_on_curve : P256.onCurve P256.gx P256.gy = true := by decide +kernel

theorem p384_base_on_curve : P384.onCurve P384.gx P384.gy = true := by decide +kernel

/-- `n · G = ∞`: `n` is the order of the P-256 base point. -/
theorem p256_order : (P256.smul P256.n P256.G).2.2 % P256.p = 0 := by native_decide

theorem p384_order : (P384.smul P384.n P384.G).2.2 % P384.p = 0 := by native_decide

theorem ecdsa_p256_sha256_valid : verifyDer P256 p256_pub .sha256 msg p256_sig = true := by native_decide

theorem ecdsa_p256_rejects_tampered : verifyDer P256 p256_pub .sha256 badMsg p256_sig = false := by native_decide

theorem ecdsa_p384_sha384_valid : verifyDer P384 p384_pub .sha384 msg p384_sig = true := by native_decide

theorem ecdsa_p384_rejects_wrong_curve_key : verifyDer P384 p256_pub .sha384 msg p384_sig = false := by native_decide

theorem rsa_pkcs1_sha256_valid : RSA.verifyPkcs1 rsaKey .sha256 msg rsa_pkcs1_sig = true := by native_decide

theorem rsa_pkcs1_rejects_tampered : RSA.verifyPkcs1 rsaKey .sha256 badMsg rsa_pkcs1_sig = false := by native_decide

theorem rsa_pkcs1_rejects_wrong_hash : RSA.verifyPkcs1 rsaKey .sha384 msg rsa_pkcs1_sig = false := by native_decide

theorem rsa_pss_sha384_valid : RSA.verifyPss rsaKey .sha384 msg rsa_pss384_sig = true := by native_decide

theorem rsa_pss_rejects_tampered : RSA.verifyPss rsaKey .sha384 badMsg rsa_pss384_sig = false := by native_decide

end LeanTLS.Spec.Signatures

