import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Stability: Errors end the connection cleanly

Primary specs (shown on veriapps.org; `specs.csv` is generated from these docstrings).
Each is the conjunction of the secondary specs it rests on; the proof of the same name is
in `SRC/LEAN/PROOFS/LeanTLSProofs/Stability/ErrorHandling.lean`.
-/

namespace LeanTLSSpec

/--PRIMARY SPEC
After a fatal error the connection is marked failed: it sends at most the one alert for that
error, and from then on writing, reading, KeyUpdate and closing send and receive nothing. Every
alert LeanTLS sends is fatal except close_notify and user_canceled, and a fatal alert from the
other side ends the read with an error without sending anything back.
-/
def fatal_error_ends_the_connection : Prop :=
  LeanTLS.Requirements.Spec.T74_failure ∧
  LeanTLS.Requirements.Spec.T27_alerts ∧
  LeanTLS.Requirements.Spec.T99_error_alerts ∧
  LeanTLS.Requirements.Spec.T33_deadline

/--PRIMARY SPEC
Records that are too long, empty handshake or alert fragments, change_cipher_spec records
outside the one place the standard allows them, records of the wrong type, and records that
interrupt a half-received handshake message are refused with record_overflow or
unexpected_message, by the client and by the server, during and after the handshake. Every
handshake message the client or server refuses ends the handshake with the matching alert.
-/
def unexpected_records_are_refused : Prop :=
  LeanTLS.Requirements.Spec.T3_record_length ∧
  LeanTLS.Requirements.Spec.T6_no_empty_fragments ∧
  LeanTLS.Requirements.Spec.T8_ccs ∧
  LeanTLS.Requirements.Spec.T8_hs_ccs ∧
  LeanTLS.Requirements.Spec.T8_unexpected_record ∧
  LeanTLS.Requirements.Spec.T8_unexpected_inner ∧
  LeanTLS.Requirements.Spec.T9_no_interleave ∧
  LeanTLS.Requirements.Spec.T69_ccs ∧
  LeanTLS.Requirements.Spec.T69_records ∧
  LeanTLS.Requirements.Spec.T69_decisions ∧
  LeanTLS.Requirements.Spec.T70_client_hello ∧
  LeanTLS.Requirements.Spec.T70_finished ∧
  LeanTLS.Requirements.Spec.T75_after_handshake

/--PRIMARY SPEC
A read reports the end of the data only after an authenticated close_notify alert from the other
side; if the connection just drops, the read fails with a truncation error, so a cut-off
transfer is never taken for a complete one. close_notify and user_canceled are sent as warnings,
user_canceled is always followed by close_notify, and the client ignores session tickets from
the server.
-/
def connections_close_cleanly : Prop :=
  LeanTLS.Requirements.Spec.T9_close_notify ∧
  LeanTLS.Requirements.Spec.T9_eof ∧
  LeanTLS.Requirements.Spec.T9_read_contract ∧
  LeanTLS.Requirements.Spec.T9_read_outcome ∧
  LeanTLS.Requirements.Spec.T98_closure_alerts ∧
  LeanTLS.Requirements.Spec.T95_new_session_ticket

end LeanTLSSpec
