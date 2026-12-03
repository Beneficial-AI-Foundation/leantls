import SPEC.LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.KnownAnswers
import PROOF.LeanTLSProofs.Vectors.Kernel
import PROOF.LeanTLSProofs.Vectors.Native
import PROOF.LeanTLSProofs.Vectors.RFC8448
import PROOF.LeanTLSProofs.Vectors.Server
import PROOF.LeanTLSProofs.Vectors.Signatures
import PROOF.LeanTLSProofs.Vectors.X509
/-!
# Proofs: Correctness / Known answers

One theorem per spec, with the spec's name. Most restate a lemma proved in `PROOF/LeanTLSProofs/Lemmas` or
`PROOF/LeanTLSProofs/Vectors`; merged specs combine several of them.
-/

namespace LeanTLSProofs

theorem sha256_known_answers : LeanTLSSpec.sha256_known_answers := by
  unfold LeanTLSSpec.sha256_known_answers
  exact ⟨LeanTLS.Spec.sha256_empty, LeanTLS.Spec.sha256_abc, LeanTLS.Spec.sha256_two_block⟩

theorem hmac_hkdf_known_answers : LeanTLSSpec.hmac_hkdf_known_answers := by
  unfold LeanTLSSpec.hmac_hkdf_known_answers
  exact ⟨LeanTLS.Spec.hmac_rfc4231_2, LeanTLS.Spec.hmac_rfc4231_6, LeanTLS.Spec.hkdf_rfc5869_1⟩

theorem chacha20_poly1305_known_answers : LeanTLSSpec.chacha20_poly1305_known_answers := by
  unfold LeanTLSSpec.chacha20_poly1305_known_answers
  exact ⟨LeanTLS.Spec.chacha20_block_rfc8439, LeanTLS.Spec.poly1305_rfc8439, LeanTLS.Spec.aead_rfc8439, LeanTLS.Spec.aead_rfc8439_tamper⟩

theorem x25519_known_answers : LeanTLSSpec.x25519_known_answers := by
  unfold LeanTLSSpec.x25519_known_answers
  exact ⟨LeanTLS.Spec.x25519_rfc7748_1, LeanTLS.Spec.x25519_alice_pk, LeanTLS.Spec.x25519_bob_pk, LeanTLS.Spec.x25519_dh_agree⟩

theorem rfc8448_key_exchange : LeanTLSSpec.rfc8448_key_exchange := by
  unfold LeanTLSSpec.rfc8448_key_exchange
  exact ⟨LeanTLS.Spec.RFC8448.x25519_rfc8448_pubkeys, LeanTLS.Spec.RFC8448.x25519_rfc8448_shared⟩

theorem ecdsa_rfc6979_known_answers : LeanTLSSpec.ecdsa_rfc6979_known_answers := by
  unfold LeanTLSSpec.ecdsa_rfc6979_known_answers
  exact ⟨LeanTLS.Spec.rfc6979_p256_sample_k, LeanTLS.Spec.ecdsaSign_p256_sample, LeanTLS.Spec.derSig_parse_sample⟩

theorem curve_known_answers : LeanTLSSpec.curve_known_answers := by
  unfold LeanTLSSpec.curve_known_answers
  exact ⟨LeanTLS.Spec.Signatures.p256_base_on_curve, LeanTLS.Spec.Signatures.p384_base_on_curve⟩

theorem date_known_answers : LeanTLSSpec.date_known_answers := by
  unfold LeanTLSSpec.date_known_answers
  exact ⟨LeanTLS.Spec.X509Specs.days_epoch, LeanTLS.Spec.X509Specs.days_2000, LeanTLS.Spec.X509Specs.days_leap⟩

end LeanTLSProofs
