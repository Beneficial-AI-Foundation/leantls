import SPEC.LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.ByteEncoding
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.Bytes
import SPEC.LeanTLSSpec.SECONDARY_SPECS.ByteEncoding
/-!
# Proofs: Correctness / Byte encoding

One theorem per spec, with the spec's name. Most restate a lemma proved in `PROOF/LeanTLSProofs/Lemmas` or
`PROOF/LeanTLSProofs/Vectors`; merged specs combine several of them.
-/

namespace LeanTLSProofs

theorem rd16_be16 : LeanTLSSpec.rd16_be16 :=
  LeanTLS.rd16_be16

theorem rd24_be24 : LeanTLSSpec.rd24_be24 :=
  LeanTLS.rd24_be24

theorem rd8_u8 : LeanTLSSpec.rd8_u8 :=
  LeanTLS.rd8_u8

end LeanTLSProofs
