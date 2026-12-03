import SPEC.LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.HandshakeMessages
import PROOF.LeanTLSProofs.Vectors.Server
/-!
# Proofs: Correctness / Handshake messages

One theorem per spec, with the spec's name. Most restate a lemma proved in `PROOF/LeanTLSProofs/Lemmas` or
`PROOF/LeanTLSProofs/Vectors`; merged specs combine several of them.
-/

namespace LeanTLSProofs

theorem handshake_messages_roundtrip : LeanTLSSpec.handshake_messages_roundtrip := by
  unfold LeanTLSSpec.handshake_messages_roundtrip
  exact ⟨LeanTLS.Spec.clientHello_roundtrip, LeanTLS.Spec.serverHello_roundtrip⟩

end LeanTLSProofs
