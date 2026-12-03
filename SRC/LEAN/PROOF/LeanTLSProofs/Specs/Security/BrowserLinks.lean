import SPEC.LeanTLSSpec.SPECS_FOR_HUMANS.Security.BrowserLinks
import PROOF.LeanTLSProofs.Lemmas.LeanBrowse.Url
/-!
# Proofs: Security / Browser links

One theorem per spec, with the spec's name. Most restate a lemma proved in `PROOF/LeanTLSProofs/Lemmas` or
`PROOF/LeanTLSProofs/Vectors`; merged specs combine several of them.
-/

namespace LeanTLSProofs

theorem removeDots_no_dotdot : LeanTLSSpec.removeDots_no_dotdot :=
  LeanBrowse.removeDots_no_dotdot

theorem removeDots_no_dot : LeanTLSSpec.removeDots_no_dot :=
  LeanBrowse.removeDots_no_dot

end LeanTLSProofs
