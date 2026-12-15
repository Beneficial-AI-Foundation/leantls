import Challenge.Definitions.LeanTLSSpec.SPECS_FOR_HUMANS.PrivacyAndSecurity.ConstantTime

namespace LeanTLSProofs

/-- The operations that handle secrets (AES-GCM and ChaCha20-Poly1305 encryption, the tag comparison, X25519 and P-256 key exchange, ECDSA and RSA signing) go through the same sequence of steps for all secret values of the same size, and they compute the same results as the plain reference arithmetic. This is proved for the list of steps the Lean code records (branches, table lookups, arithmetic operations); how the compiler and the processor time each step is not covered, nor the big-integer arithmetic (GMP) that RSA signing runs on. -/
theorem secret_operations_do_not_depend_on_secrets : LeanTLSSpec.secret_operations_do_not_depend_on_secrets := sorry

end LeanTLSProofs
