import LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.ServerHandshake
import LeanTLSProofs.Secondary.Rfc9846
import LeanTLSProofs.Secondary.ServerSide
import LeanTLSProofs.Secondary.Engine
import LeanTLSProofs.Secondary.Primitives
import LeanTLSProofs.Secondary.ConstantTime
import LeanTLSProofs.Secondary.Rfc9846Changes
import LeanTLSProofs.Secondary.Mathematics
import LeanTLSProofs.Secondary.Browser
/-!
# Proofs: Correctness / ServerHandshake

Each primary spec is the conjunction of secondary specs, each proved by the requirement
theorem of the same name.
-/

namespace LeanTLSProofs

theorem server_accepts_only_valid_client_hello : LeanTLSSpec.server_accepts_only_valid_client_hello := by
  unfold LeanTLSSpec.server_accepts_only_valid_client_hello
  exact ⟨LeanTLS.Requirements.Proofs.T23_server_accepts,
    LeanTLS.Requirements.Proofs.T23b_server_refuses,
    LeanTLS.Requirements.Proofs.T23c_server_alerts,
    LeanTLS.Requirements.Proofs.T23c_no_group,
    LeanTLS.Requirements.Proofs.T23d_hrr,
    LeanTLS.Requirements.Proofs.T23d_retry_only,
    LeanTLS.Requirements.Proofs.T23e_second_hello,
    LeanTLS.Requirements.Proofs.T23f_skip_early,
    LeanTLS.Requirements.Proofs.T23f_no_skip,
    LeanTLS.Requirements.Proofs.T45_suites,
    LeanTLS.Requirements.Proofs.T45_legacy_version,
    LeanTLS.Requirements.Proofs.T45_unknown_exts,
    LeanTLS.Requirements.Proofs.T47_missing_extension⟩

theorem server_messages_follow_rfc : LeanTLSSpec.server_messages_follow_rfc := by
  unfold LeanTLSSpec.server_messages_follow_rfc
  exact ⟨LeanTLS.Requirements.Proofs.T24_server_flight,
    LeanTLS.Requirements.Proofs.T25_server_hello,
    LeanTLS.Requirements.Proofs.T25b_hello_retry,
    LeanTLS.Requirements.Proofs.T26_server_order,
    LeanTLS.Requirements.Proofs.T72_server_shape,
    LeanTLS.Requirements.Proofs.T48_compat,
    LeanTLS.Requirements.Proofs.T44_sig_algs_cert⟩

end LeanTLSProofs
