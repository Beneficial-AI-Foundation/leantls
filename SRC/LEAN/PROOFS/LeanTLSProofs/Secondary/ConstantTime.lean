import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLS.Requirements.CT
/-!
# Proofs of the secondary specs in `SECONDARY_SPECS/ConstantTime.lean`

Each is the requirement theorem of the same name.
-/

namespace LeanTLS.Requirements.Proofs

theorem T86_field : LeanTLS.Requirements.Spec.T86_field := @LeanTLS.Requirements.T86_field

theorem T87_complete : LeanTLS.Requirements.Spec.T87_complete := @LeanTLS.Requirements.T87_complete

theorem T88_x25519 : LeanTLS.Requirements.Spec.T88_x25519 := @LeanTLS.Requirements.T88_x25519

theorem T89_p256 : LeanTLS.Requirements.Spec.T89_p256 := @LeanTLS.Requirements.T89_p256

theorem T90_ecdsa : LeanTLS.Requirements.Spec.T90_ecdsa := @LeanTLS.Requirements.T90_ecdsa

theorem T91_ticks : LeanTLS.Requirements.Spec.T91_ticks := @LeanTLS.Requirements.T91_ticks

theorem T92_fixed_length : LeanTLS.Requirements.Spec.T92_fixed_length := @LeanTLS.Requirements.T92_fixed_length

end LeanTLS.Requirements.Proofs
