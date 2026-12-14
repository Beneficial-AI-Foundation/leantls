import LeanTLSSpec.SPECS_FOR_HUMANS.Stability.ErrorHandling
import LeanTLSProofs.Secondary.Rfc9846
import LeanTLSProofs.Secondary.ServerSide
import LeanTLSProofs.Secondary.Engine
import LeanTLSProofs.Secondary.Primitives
import LeanTLSProofs.Secondary.ConstantTime
import LeanTLSProofs.Secondary.Rfc9846Changes
import LeanTLSProofs.Secondary.Mathematics
import LeanTLSProofs.Secondary.Browser
/-!
# Proofs: Stability / ErrorHandling

Each primary spec is the conjunction of secondary specs, each proved by the requirement
theorem of the same name.
-/

namespace LeanTLSProofs

theorem fatal_error_ends_the_connection : LeanTLSSpec.fatal_error_ends_the_connection := by
  unfold LeanTLSSpec.fatal_error_ends_the_connection
  exact ⟨LeanTLS.Requirements.Proofs.T74_failure,
    LeanTLS.Requirements.Proofs.T27_alerts,
    LeanTLS.Requirements.Proofs.T99_error_alerts,
    LeanTLS.Requirements.Proofs.T33_deadline⟩

theorem unexpected_records_are_refused : LeanTLSSpec.unexpected_records_are_refused := by
  unfold LeanTLSSpec.unexpected_records_are_refused
  exact ⟨LeanTLS.Requirements.Proofs.T3_record_length,
    LeanTLS.Requirements.Proofs.T6_no_empty_fragments,
    LeanTLS.Requirements.Proofs.T8_ccs,
    LeanTLS.Requirements.Proofs.T8_hs_ccs,
    LeanTLS.Requirements.Proofs.T8_unexpected_record,
    LeanTLS.Requirements.Proofs.T8_unexpected_inner,
    LeanTLS.Requirements.Proofs.T9_no_interleave,
    LeanTLS.Requirements.Proofs.T69_ccs,
    LeanTLS.Requirements.Proofs.T69_records,
    LeanTLS.Requirements.Proofs.T69_decisions,
    LeanTLS.Requirements.Proofs.T70_client_hello,
    LeanTLS.Requirements.Proofs.T70_finished,
    LeanTLS.Requirements.Proofs.T75_after_handshake⟩

theorem connections_close_cleanly : LeanTLSSpec.connections_close_cleanly := by
  unfold LeanTLSSpec.connections_close_cleanly
  exact ⟨LeanTLS.Requirements.Proofs.T9_close_notify,
    LeanTLS.Requirements.Proofs.T9_eof,
    LeanTLS.Requirements.Proofs.T9_read_contract,
    LeanTLS.Requirements.Proofs.T9_read_outcome,
    LeanTLS.Requirements.Proofs.T98_closure_alerts,
    LeanTLS.Requirements.Proofs.T95_new_session_ticket⟩

end LeanTLSProofs
