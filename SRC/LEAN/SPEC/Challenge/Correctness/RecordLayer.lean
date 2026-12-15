import Challenge.Definitions.LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.RecordLayer

namespace LeanTLSProofs

/-- Every record either side sends is well-formed: a defined record type, the version field RFC 9846 requires, at most 2^14 bytes of content, no empty handshake or alert fragments, and a key change only at a record boundary. Records are encrypted with AES-128-GCM or ChaCha20-Poly1305 as the cipher suite says, with keys of the right length, and the receiving side's checks accept what the sending side produced. -/
theorem records_sent_are_well_formed : LeanTLSSpec.records_sent_are_well_formed := sorry

end LeanTLSProofs
