import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLS.Requirements.Engine
/-!
# Proofs of the secondary specs in `SECONDARY_SPECS/Engine.lean`

Each is the requirement theorem of the same name.
-/

namespace LeanTLS.Requirements.Proofs

theorem T69_ccs : LeanTLS.Requirements.Spec.T69_ccs := @LeanTLS.Requirements.T69_ccs

theorem T69_records : LeanTLS.Requirements.Spec.T69_records := @LeanTLS.Requirements.T69_records

theorem T69_decisions : LeanTLS.Requirements.Spec.T69_decisions := @LeanTLS.Requirements.T69_decisions

theorem T70_client_hello : LeanTLS.Requirements.Spec.T70_client_hello := @LeanTLS.Requirements.T70_client_hello

theorem T70_finished : LeanTLS.Requirements.Spec.T70_finished := @LeanTLS.Requirements.T70_finished

theorem T71_alignment : LeanTLS.Requirements.Spec.T71_alignment := @LeanTLS.Requirements.T71_alignment

theorem T72_server_shape : LeanTLS.Requirements.Spec.T72_server_shape := @LeanTLS.Requirements.T72_server_shape

theorem T73_client_connected : LeanTLS.Requirements.Spec.T73_client_connected := @LeanTLS.Requirements.T73_client_connected

theorem T73_encrypted_extensions : LeanTLS.Requirements.Spec.T73_encrypted_extensions := @LeanTLS.Requirements.T73_encrypted_extensions

theorem T74_failure : LeanTLS.Requirements.Spec.T74_failure := @LeanTLS.Requirements.T74_failure

theorem T75_after_handshake : LeanTLS.Requirements.Spec.T75_after_handshake := @LeanTLS.Requirements.T75_after_handshake

end LeanTLS.Requirements.Proofs
