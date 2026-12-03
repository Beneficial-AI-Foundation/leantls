import SPEC.LeanTLSSpec.SPECS_FOR_HUMANS.Security.Encryption
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.AEAD
/-!
# Proofs: Security / Encryption

One theorem per spec, with the spec's name. Most restate a lemma proved in `PROOF/LeanTLSProofs/Lemmas` or
`PROOF/LeanTLSProofs/Vectors`; merged specs combine several of them.
-/

namespace LeanTLSProofs

theorem openMsg_some_tag : LeanTLSSpec.openMsg_some_tag :=
  LeanTLS.AEAD.openMsg_some_tag

end LeanTLSProofs
