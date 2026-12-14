import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLS.Requirements.Prim
/-!
# Proofs of the secondary specs in `SECONDARY_SPECS/Primitives.lean`

Each is the requirement theorem of the same name.
-/

namespace LeanTLS.Requirements.Proofs

theorem T76_chacha_poly : LeanTLS.Requirements.Spec.T76_chacha_poly := @LeanTLS.Requirements.T76_chacha_poly

theorem T77_hmac_hkdf : LeanTLS.Requirements.Spec.T77_hmac_hkdf := @LeanTLS.Requirements.T77_hmac_hkdf

theorem T78_x25519 : LeanTLS.Requirements.Spec.T78_x25519 := @LeanTLS.Requirements.T78_x25519

theorem T79_ecdh_p256 : LeanTLS.Requirements.Spec.T79_ecdh_p256 := @LeanTLS.Requirements.T79_ecdh_p256

theorem T79_digits : LeanTLS.Requirements.Spec.T79_digits := @LeanTLS.Requirements.T79_digits

theorem T84_any_order : LeanTLS.Requirements.Spec.T84_any_order := @LeanTLS.Requirements.T84_any_order

theorem T85_read_keys : LeanTLS.Requirements.Spec.T85_read_keys := @LeanTLS.Requirements.T85_read_keys

end LeanTLS.Requirements.Proofs
