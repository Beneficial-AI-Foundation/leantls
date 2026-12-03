import SPEC.LeanTLSSpec.SECONDARY_SPECS.Certificates
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.X509
import SPEC.LeanTLSSpec.SPECS_FOR_HUMANS.Security.Certificates
/-!
# Proofs: Security / Certificates

One theorem per spec, with the spec's name. Most restate a lemma proved in `PROOF/LeanTLSProofs/Lemmas` or
`PROOF/LeanTLSProofs/Vectors`; merged specs combine several of them.
-/

namespace LeanTLSProofs

theorem matchLabels_wild_one : LeanTLSSpec.matchLabels_wild_one :=
  LeanTLS.X509.matchLabels_wild_one

theorem matchLabels_wild_not_parent : LeanTLSSpec.matchLabels_wild_not_parent :=
  LeanTLS.X509.matchLabels_wild_not_parent

theorem matchLabels_wild_tld : LeanTLSSpec.matchLabels_wild_tld :=
  LeanTLS.X509.matchLabels_wild_tld

end LeanTLSProofs
