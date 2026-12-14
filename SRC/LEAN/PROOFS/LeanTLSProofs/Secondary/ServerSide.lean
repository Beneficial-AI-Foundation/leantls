import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLS.Requirements.Srv
/-!
# Proofs of the secondary specs in `SECONDARY_SPECS/ServerSide.lean`

Each is the requirement theorem of the same name.
-/

namespace LeanTLS.Requirements.Proofs

theorem T42_flight : LeanTLS.Requirements.Spec.T42_flight := @LeanTLS.Requirements.T42_flight

theorem T42_final : LeanTLS.Requirements.Spec.T42_final := @LeanTLS.Requirements.T42_final

theorem T42_cert_request : LeanTLS.Requirements.Spec.T42_cert_request := @LeanTLS.Requirements.T42_cert_request

theorem T43_server_identity : LeanTLS.Requirements.Spec.T43_server_identity := @LeanTLS.Requirements.T43_server_identity

theorem T43_refuse : LeanTLS.Requirements.Spec.T43_refuse := @LeanTLS.Requirements.T43_refuse

theorem T43_chain_info : LeanTLS.Requirements.Spec.T43_chain_info := @LeanTLS.Requirements.T43_chain_info

theorem T44_sig_algs_cert : LeanTLS.Requirements.Spec.T44_sig_algs_cert := @LeanTLS.Requirements.T44_sig_algs_cert

theorem T44_client_verifies : LeanTLS.Requirements.Spec.T44_client_verifies := @LeanTLS.Requirements.T44_client_verifies

theorem T45_suites : LeanTLS.Requirements.Spec.T45_suites := @LeanTLS.Requirements.T45_suites

theorem T45_legacy_version : LeanTLS.Requirements.Spec.T45_legacy_version := @LeanTLS.Requirements.T45_legacy_version

theorem T45_unknown_exts : LeanTLS.Requirements.Spec.T45_unknown_exts := @LeanTLS.Requirements.T45_unknown_exts

theorem T46_fragments : LeanTLS.Requirements.Spec.T46_fragments := @LeanTLS.Requirements.T46_fragments

theorem T46_app_data : LeanTLS.Requirements.Spec.T46_app_data := @LeanTLS.Requirements.T46_app_data

theorem T46_record_headers : LeanTLS.Requirements.Spec.T46_record_headers := @LeanTLS.Requirements.T46_record_headers

theorem T47_missing_extension : LeanTLS.Requirements.Spec.T47_missing_extension := @LeanTLS.Requirements.T47_missing_extension

theorem T47_certificates_sni : LeanTLS.Requirements.Spec.T47_certificates_sni := @LeanTLS.Requirements.T47_certificates_sni

theorem T48_compat : LeanTLS.Requirements.Spec.T48_compat := @LeanTLS.Requirements.T48_compat

end LeanTLS.Requirements.Proofs
