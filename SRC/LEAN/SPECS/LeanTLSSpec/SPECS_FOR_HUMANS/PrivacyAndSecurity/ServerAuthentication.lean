import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Privacy & Security: The client talks only to the server it asked for

Primary specs (shown on veriapps.org; `specs.csv` is generated from these docstrings).
Each is the conjunction of the secondary specs it rests on; the proof of the same name is
in `SRC/LEAN/PROOFS/LeanTLSProofs/PrivacyAndSecurity/ServerAuthentication.lean`.
-/

namespace LeanTLSSpec

/--PRIMARY SPEC
The client completes a handshake only after the server has sent, in order, EncryptedExtensions
(and optionally a request for a client certificate), a non-empty certificate chain, a valid
signature over the handshake made with that certificate's key (ECDSA P-256/P-384 or RSA-PSS),
and a correct Finished message. Unless the caller switches certificate checking off, the chain
must also pass validation for the requested host name at the current time. A chain that fails is
refused with bad_certificate, and a signature or Finished that does not verify with
decrypt_error.
-/
def client_connects_only_to_authenticated_server : Prop :=
  LeanTLS.Requirements.Spec.T73_client_connected ∧
  LeanTLS.Requirements.Spec.T73_encrypted_extensions ∧
  LeanTLS.Requirements.Spec.T15_order ∧
  LeanTLS.Requirements.Spec.T15_unexpected ∧
  LeanTLS.Requirements.Spec.T15_flight ∧
  LeanTLS.Requirements.Spec.T16_finished ∧
  LeanTLS.Requirements.Spec.T17_certificate_verify ∧
  LeanTLS.Requirements.Spec.T41b_bad_certificate

/--PRIMARY SPEC
Only TLS 1.3 is ever negotiated, by the client and by the server. A server reply that offers TLS
1.2 or older is refused: with illegal_parameter when it carries the downgrade marker of RFC 9846
§4.2.3, and with protocol_version otherwise.
-/
def only_tls13_is_negotiated : Prop :=
  LeanTLS.Requirements.Spec.T13_downgrade ∧
  LeanTLS.Requirements.Spec.T13_tls12 ∧
  LeanTLS.Requirements.Spec.T13_ssl3 ∧
  LeanTLS.Requirements.Spec.T94_versions

end LeanTLSSpec
