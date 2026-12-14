import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Correctness: The server side of the handshake follows RFC 9846

Primary specs (shown on veriapps.org; `specs.csv` is generated from these docstrings).
Each is the conjunction of the secondary specs it rests on; the proof of the same name is
in `SRC/LEAN/PROOFS/LeanTLSProofs/Correctness/ServerHandshake.lean`.
-/

namespace LeanTLSSpec

/--PRIMARY SPEC
The server goes on with a ClientHello only if it offers TLS 1.3 and a cipher suite, signature
scheme and key-share group the server supports, with a key share of the right length, no
repeated extensions and no compression; otherwise it refuses with the alert RFC 9846 names.
Cipher suites and extensions it does not know are ignored, and if the client's key share is for
a group it cannot use, it asks once, with a HelloRetryRequest, for one it can.
-/
def server_accepts_only_valid_client_hello : Prop :=
  LeanTLS.Requirements.Spec.T23_server_accepts ∧
  LeanTLS.Requirements.Spec.T23b_server_refuses ∧
  LeanTLS.Requirements.Spec.T23c_server_alerts ∧
  LeanTLS.Requirements.Spec.T23c_no_group ∧
  LeanTLS.Requirements.Spec.T23d_hrr ∧
  LeanTLS.Requirements.Spec.T23d_retry_only ∧
  LeanTLS.Requirements.Spec.T23e_second_hello ∧
  LeanTLS.Requirements.Spec.T23f_skip_early ∧
  LeanTLS.Requirements.Spec.T23f_no_skip ∧
  LeanTLS.Requirements.Spec.T45_suites ∧
  LeanTLS.Requirements.Spec.T45_legacy_version ∧
  LeanTLS.Requirements.Spec.T45_unknown_exts ∧
  LeanTLS.Requirements.Spec.T47_missing_extension

/--PRIMARY SPEC
The server sends its messages in the order RFC 9846 sets: ServerHello (after a HelloRetryRequest
if one was needed), then, encrypted, EncryptedExtensions, its certificate chain, a
CertificateVerify signature and Finished, each in the form the RFC requires. It expects the
client's messages in RFC order too, refusing anything else with unexpected_message.
-/
def server_messages_follow_rfc : Prop :=
  LeanTLS.Requirements.Spec.T24_server_flight ∧
  LeanTLS.Requirements.Spec.T25_server_hello ∧
  LeanTLS.Requirements.Spec.T25b_hello_retry ∧
  LeanTLS.Requirements.Spec.T26_server_order ∧
  LeanTLS.Requirements.Spec.T72_server_shape ∧
  LeanTLS.Requirements.Spec.T48_compat ∧
  LeanTLS.Requirements.Spec.T44_sig_algs_cert

end LeanTLSSpec
