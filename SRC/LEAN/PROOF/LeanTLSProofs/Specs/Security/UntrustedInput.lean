import SPEC.LeanTLSSpec.SPECS_FOR_HUMANS.Security.UntrustedInput
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.ASN1
/-!
# Proofs: Security / Untrusted input

One theorem per spec, with the spec's name. Most restate a lemma proved in `PROOF/LeanTLSProofs/Lemmas` or
`PROOF/LeanTLSProofs/Vectors`; merged specs combine several of them.
-/

namespace LeanTLSProofs

theorem tlv_bounds : LeanTLSSpec.tlv_bounds :=
  LeanTLS.ASN1.tlv_bounds

end LeanTLSProofs
