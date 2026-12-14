import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Correctness: The client side of the handshake follows RFC 9846

Primary specs (shown on veriapps.org; `specs.csv` is generated from these docstrings).
Each is the conjunction of the secondary specs it rests on; the proof of the same name is
in `SRC/LEAN/PROOFS/LeanTLSProofs/Correctness/ClientHandshake.lean`.
-/

namespace LeanTLSSpec

/--PRIMARY SPEC
The client's first message (ClientHello) offers only what RFC 9846 allows: TLS 1.3 only, the
cipher suites ChaCha20-Poly1305 and AES-128-GCM, the groups X25519 and P-256, no MD5, SHA-1,
SHA-224 or DSA signature schemes, and a server name only for host names, never for IP addresses.
After a HelloRetryRequest the second ClientHello changes only the key share and the cookie.
-/
def client_hello_follows_rfc : Prop :=
  LeanTLS.Requirements.Spec.T22_client_hello ∧
  LeanTLS.Requirements.Spec.T22_no_sni_for_ip ∧
  LeanTLS.Requirements.Spec.T103_groups ∧
  LeanTLS.Requirements.Spec.T29_flights ∧
  LeanTLS.Requirements.Spec.T100_length_bounds

/--PRIMARY SPEC
The client accepts a ServerHello only if it selects TLS 1.3, echoes the client's session id,
picks a cipher suite and key-share group the client offered, uses no compression and carries
only allowed extensions, each once. A second HelloRetryRequest, or one that would change
nothing, is refused, and after a HelloRetryRequest the handshake transcript holds the hash of
the first ClientHello, as RFC 9846 §4.1 says.
-/
def client_checks_server_hello : Prop :=
  LeanTLS.Requirements.Spec.T12_serverHello_accepted ∧
  LeanTLS.Requirements.Spec.T14_second_hrr ∧
  LeanTLS.Requirements.Spec.T14_retry ∧
  LeanTLS.Requirements.Spec.T14_no_change ∧
  LeanTLS.Requirements.Spec.T102_hello_checks ∧
  LeanTLS.Requirements.Spec.T19_extensions ∧
  LeanTLS.Requirements.Spec.T51_suites ∧
  LeanTLS.Requirements.Spec.T101_transcript_hash

/--PRIMARY SPEC
The server's certificate message must hold at least one certificate, an empty request context
and no certificate extensions; otherwise the handshake stops with decode_error,
illegal_parameter or unsupported_extension. A request for a client certificate is checked
(signature algorithms present, no repeated or disallowed extensions), and the client, which has
no certificate, answers it with an empty certificate message before its Finished.
-/
def client_handles_the_server_flight : Prop :=
  LeanTLS.Requirements.Spec.T42_flight ∧
  LeanTLS.Requirements.Spec.T42_final ∧
  LeanTLS.Requirements.Spec.T42_cert_request ∧
  LeanTLS.Requirements.Spec.T18_certificate ∧
  LeanTLS.Requirements.Spec.T18_empty ∧
  LeanTLS.Requirements.Spec.T18_entry_extension

end LeanTLSSpec
