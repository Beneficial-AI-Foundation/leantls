import LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.ClientHandshake
import LeanTLSProofs.Secondary.Rfc9846
import LeanTLSProofs.Secondary.ServerSide
import LeanTLSProofs.Secondary.Engine
import LeanTLSProofs.Secondary.Primitives
import LeanTLSProofs.Secondary.ConstantTime
import LeanTLSProofs.Secondary.Rfc9846Changes
import LeanTLSProofs.Secondary.Mathematics
import LeanTLSProofs.Secondary.Browser
/-!
# Proofs: Correctness / ClientHandshake

Each primary spec is the conjunction of secondary specs, each proved by the requirement
theorem of the same name.
-/

namespace LeanTLSProofs

theorem client_hello_follows_rfc : LeanTLSSpec.client_hello_follows_rfc := by
  unfold LeanTLSSpec.client_hello_follows_rfc
  exact ⟨LeanTLS.Requirements.Proofs.T22_client_hello,
    LeanTLS.Requirements.Proofs.T22_no_sni_for_ip,
    LeanTLS.Requirements.Proofs.T103_groups,
    LeanTLS.Requirements.Proofs.T29_flights,
    LeanTLS.Requirements.Proofs.T100_length_bounds⟩

theorem client_checks_server_hello : LeanTLSSpec.client_checks_server_hello := by
  unfold LeanTLSSpec.client_checks_server_hello
  exact ⟨LeanTLS.Requirements.Proofs.T12_serverHello_accepted,
    LeanTLS.Requirements.Proofs.T14_second_hrr,
    LeanTLS.Requirements.Proofs.T14_retry,
    LeanTLS.Requirements.Proofs.T14_no_change,
    LeanTLS.Requirements.Proofs.T102_hello_checks,
    LeanTLS.Requirements.Proofs.T19_extensions,
    LeanTLS.Requirements.Proofs.T51_suites,
    LeanTLS.Requirements.Proofs.T101_transcript_hash⟩

theorem client_handles_the_server_flight : LeanTLSSpec.client_handles_the_server_flight := by
  unfold LeanTLSSpec.client_handles_the_server_flight
  exact ⟨LeanTLS.Requirements.Proofs.T42_flight,
    LeanTLS.Requirements.Proofs.T42_final,
    LeanTLS.Requirements.Proofs.T42_cert_request,
    LeanTLS.Requirements.Proofs.T18_certificate,
    LeanTLS.Requirements.Proofs.T18_empty,
    LeanTLS.Requirements.Proofs.T18_entry_extension⟩

end LeanTLSProofs
