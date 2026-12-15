import Challenge.Definitions.LeanTLSSpec.SPECS_FOR_HUMANS.Stability.Engine

namespace LeanTLSProofs

/-- Writing, KeyUpdate and closing on a real connection run exactly the engine programs the proofs are about, with real socket operations plugged in, and the model the proofs use runs the same programs with simulated ones. The client and server handshakes start from an empty state, so nothing from an earlier connection can change their result. -/
theorem one_engine_and_no_state_between_connections : LeanTLSSpec.one_engine_and_no_state_between_connections := sorry

end LeanTLSProofs
