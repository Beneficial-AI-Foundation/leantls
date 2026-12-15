import Challenge.Definitions.LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.KeySchedule

namespace LeanTLSProofs

/-- Every key and secret of a connection is derived as RFC 9846 §7 prescribes: HKDF-Expand-Label builds its label byte for byte as specified, the handshake, application and update secrets and the Finished values follow the RFC formulas, and HMAC and HKDF match RFC 2104 and RFC 5869. -/
theorem key_schedule_follows_rfc : LeanTLSSpec.key_schedule_follows_rfc := sorry

end LeanTLSProofs
