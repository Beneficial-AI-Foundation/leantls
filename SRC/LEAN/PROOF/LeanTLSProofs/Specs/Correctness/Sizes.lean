import SPEC.LeanTLSSpec.SECONDARY_SPECS.Sizes
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.SHA256
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.HKDF
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.KeySchedule
import SPEC.LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.Sizes
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.SHA512
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.X25519
/-!
# Proofs: Correctness / Sizes

One theorem per spec, with the spec's name. Most restate a lemma proved in `PROOF/LeanTLSProofs/Lemmas` or
`PROOF/LeanTLSProofs/Vectors`; merged specs combine several of them.
-/

namespace LeanTLSProofs

theorem hash_size : LeanTLSSpec.hash_size :=
  LeanTLS.SHA256.hash_size

theorem hmac_size : LeanTLSSpec.hmac_size :=
  LeanTLS.hmac_size

theorem expand_size : LeanTLSSpec.expand_size :=
  LeanTLS.HKDF.expand_size

theorem expandLabel_size : LeanTLSSpec.expandLabel_size :=
  LeanTLS.TLS13.expandLabel_size

theorem trafficKeys_sizes : LeanTLSSpec.trafficKeys_sizes :=
  LeanTLS.TLS13.trafficKeys_sizes

theorem hash_padding_blocks : LeanTLSSpec.hash_padding_blocks := by
  unfold LeanTLSSpec.hash_padding_blocks
  exact ⟨LeanTLS.SHA256.pad_size_mod, LeanTLS.SHA512.pad_size_mod⟩

theorem x25519_clamp : LeanTLSSpec.x25519_clamp := by
  unfold LeanTLSSpec.x25519_clamp
  exact ⟨LeanTLS.X25519.clamp_mul8, LeanTLS.X25519.clamp_range⟩

theorem ladder_lt : LeanTLSSpec.ladder_lt :=
  LeanTLS.X25519.ladder_lt

end LeanTLSProofs
