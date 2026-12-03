import SPEC.LeanTLSSpec.SPECS_FOR_HUMANS.Security.ServerHandshake
import PROOF.LeanTLSProofs.Vectors.Server
/-!
# Proofs: Security / Server handshake

One theorem per spec, with the spec's name. Most restate a lemma proved in `PROOF/LeanTLSProofs/Lemmas` or
`PROOF/LeanTLSProofs/Vectors`; merged specs combine several of them.
-/

namespace LeanTLSProofs

theorem negotiate_accept : LeanTLSSpec.negotiate_accept :=
  LeanTLS.Spec.negotiate_accept

theorem negotiate_tls13_only : LeanTLSSpec.negotiate_tls13_only :=
  LeanTLS.Spec.negotiate_tls13_only

theorem identity_ofPem_matches : LeanTLSSpec.identity_ofPem_matches :=
  LeanTLS.Spec.identity_ofPem_matches

end LeanTLSProofs
