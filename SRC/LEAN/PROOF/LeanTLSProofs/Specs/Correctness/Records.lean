import SPEC.LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.Records
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.Record
import SPEC.LeanTLSSpec.SECONDARY_SPECS.Records
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.Messages
/-!
# Proofs: Correctness / Records

One theorem per spec, with the spec's name. Most restate a lemma proved in `PROOF/LeanTLSProofs/Lemmas` or
`PROOF/LeanTLSProofs/Vectors`; merged specs combine several of them.
-/

namespace LeanTLSProofs

theorem openRecord_sealRecord : LeanTLSSpec.openRecord_sealRecord :=
  LeanTLS.Record.openRecord_sealRecord

theorem parseInner_inner : LeanTLSSpec.parseInner_inner :=
  LeanTLS.Record.parseInner_inner

theorem parseHs_hsMsg : LeanTLSSpec.parseHs_hsMsg :=
  LeanTLS.Record.parseHs_hsMsg

theorem parseHs_clientHello : LeanTLSSpec.parseHs_clientHello :=
  LeanTLS.TLS13.parseHs_clientHello

end LeanTLSProofs
