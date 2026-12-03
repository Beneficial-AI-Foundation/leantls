import SPEC.LeanTLSSpec.SECONDARY_SPECS.Encryption
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.AEAD
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.ChaCha20
import SPEC.LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.Encryption
import CODE.LeanTLS.Poly1305
/-!
# Proofs: Correctness / Encryption

One theorem per spec, with the spec's name. Most restate a lemma proved in `PROOF/LeanTLSProofs/Lemmas` or
`PROOF/LeanTLSProofs/Vectors`; merged specs combine several of them.
-/

namespace LeanTLSProofs

theorem openMsg_sealMsg : LeanTLSSpec.openMsg_sealMsg :=
  LeanTLS.AEAD.openMsg_sealMsg

theorem sealMsg_size : LeanTLSSpec.sealMsg_size :=
  LeanTLS.AEAD.sealMsg_size

theorem encrypt_encrypt : LeanTLSSpec.encrypt_encrypt :=
  LeanTLS.ChaCha20.encrypt_encrypt

theorem macFast_eq : LeanTLSSpec.macFast_eq :=
  LeanTLS.Poly1305.macFast_eq

end LeanTLSProofs
