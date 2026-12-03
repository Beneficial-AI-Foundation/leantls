import SPEC.LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.Browser
import PROOF.LeanTLSProofs.Lemmas.LeanBrowse.Chunked
/-!
# Proofs: Correctness / Browser

One theorem per spec, with the spec's name. Most restate a lemma proved in `PROOF/LeanTLSProofs/Lemmas` or
`PROOF/LeanTLSProofs/Vectors`; merged specs combine several of them.
-/

namespace LeanTLSProofs

theorem decode_encode : LeanTLSSpec.decode_encode :=
  LeanBrowse.Chunked.decode_encode

end LeanTLSProofs
