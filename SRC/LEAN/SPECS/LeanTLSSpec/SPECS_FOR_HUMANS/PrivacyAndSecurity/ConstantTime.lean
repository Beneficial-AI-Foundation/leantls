import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Privacy & Security: Timing does not reveal secrets

Primary specs (shown on veriapps.org; `specs.csv` is generated from these docstrings).
Each is the conjunction of the secondary specs it rests on; the proof of the same name is
in `SRC/LEAN/PROOFS/LeanTLSProofs/PrivacyAndSecurity/ConstantTime.lean`.
-/

namespace LeanTLSSpec

/--PRIMARY SPEC
The operations that handle secrets (AES-GCM and ChaCha20-Poly1305 encryption, the tag
comparison, X25519 and P-256 key exchange, ECDSA and RSA signing) go through the same sequence
of steps for all secret values of the same size, and they compute the same results as the plain
reference arithmetic. This is proved for the list of steps the Lean code records (branches,
table lookups, arithmetic operations); how the compiler and the processor time each step is not
covered, nor the big-integer arithmetic (GMP) that RSA signing runs on.
-/
def secret_operations_do_not_depend_on_secrets : Prop :=
  LeanTLS.Requirements.Spec.T59_aead_trace ∧
  LeanTLS.Requirements.Spec.T60_ecc_trace ∧
  LeanTLS.Requirements.Spec.T61_rsa_trace ∧
  LeanTLS.Requirements.Spec.T86_field ∧
  LeanTLS.Requirements.Spec.T87_complete ∧
  LeanTLS.Requirements.Spec.T88_x25519 ∧
  LeanTLS.Requirements.Spec.T89_p256 ∧
  LeanTLS.Requirements.Spec.T90_ecdsa ∧
  LeanTLS.Requirements.Spec.T91_ticks ∧
  LeanTLS.Requirements.Spec.T92_fixed_length

end LeanTLSSpec
