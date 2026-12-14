import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLS.Requirements.Rfc9846
/-!
# Proofs of the secondary specs in `SECONDARY_SPECS/Rfc9846Changes.lean`

Each is the requirement theorem of the same name.
-/

namespace LeanTLS.Requirements.Proofs

theorem T93_key_shares : LeanTLS.Requirements.Spec.T93_key_shares := @LeanTLS.Requirements.T93_key_shares

theorem T94_versions : LeanTLS.Requirements.Spec.T94_versions := @LeanTLS.Requirements.T94_versions

theorem T95_new_session_ticket : LeanTLS.Requirements.Spec.T95_new_session_ticket := @LeanTLS.Requirements.T95_new_session_ticket

theorem T96_key_usage : LeanTLS.Requirements.Spec.T96_key_usage := @LeanTLS.Requirements.T96_key_usage

theorem T97_key_update_limits : LeanTLS.Requirements.Spec.T97_key_update_limits := @LeanTLS.Requirements.T97_key_update_limits

theorem T98_closure_alerts : LeanTLS.Requirements.Spec.T98_closure_alerts := @LeanTLS.Requirements.T98_closure_alerts

theorem T99_error_alerts : LeanTLS.Requirements.Spec.T99_error_alerts := @LeanTLS.Requirements.T99_error_alerts

theorem T100_length_bounds : LeanTLS.Requirements.Spec.T100_length_bounds := @LeanTLS.Requirements.T100_length_bounds

theorem T101_transcript_hash : LeanTLS.Requirements.Spec.T101_transcript_hash := @LeanTLS.Requirements.T101_transcript_hash

theorem T102_hello_checks : LeanTLS.Requirements.Spec.T102_hello_checks := @LeanTLS.Requirements.T102_hello_checks

theorem T103_groups : LeanTLS.Requirements.Spec.T103_groups := @LeanTLS.Requirements.T103_groups

theorem T104_rsa_key : LeanTLS.Requirements.Spec.T104_rsa_key := @LeanTLS.Requirements.T104_rsa_key

theorem T105_ec_key_digits : LeanTLS.Requirements.Spec.T105_ec_key_digits := @LeanTLS.Requirements.T105_ec_key_digits

end LeanTLS.Requirements.Proofs
