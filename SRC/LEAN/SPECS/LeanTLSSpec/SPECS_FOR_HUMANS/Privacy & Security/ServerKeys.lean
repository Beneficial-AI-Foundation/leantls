import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Privacy & Security: The server's own keys and certificates

Primary specs (shown on veriapps.org; `specs.csv` is generated from these docstrings).
Each is the conjunction of the secondary specs it rests on; the proof of the same name is
in `SRC/LEAN/PROOFS/LeanTLSProofs/PrivacyAndSecurity/ServerKeys.lean`.
-/

namespace LeanTLSSpec

/--PRIMARY SPEC
The server loads only a private key that is a well-formed PKCS#1, SEC 1 or PKCS#8 key in strict
PEM whose parts are consistent with each other, and only if it matches the server's certificate;
every CertificateVerify signature is checked with the public key before it is sent. Whether the
two secret numbers of an RSA key are really prime is not checked.
-/
def server_private_keys_are_checked_on_load : Prop :=
  LeanTLS.Requirements.Spec.T67_private_keys ∧
  LeanTLS.Requirements.Spec.T104_rsa_key ∧
  LeanTLS.Requirements.Spec.T105_ec_key_digits ∧
  LeanTLS.Requirements.Spec.T53_server_identity

/--PRIMARY SPEC
The server picks, among the certificates the application offers for the requested name, one
whose key can sign with a scheme the client accepts and whose certificate allows signing,
preferring chains signed with algorithms the client listed and avoiding SHA-1 wherever an
alternative exists. For lack of a certificate it refuses the handshake only when no offered
certificate is acceptable, and it sends its own certificate first, with no certificate
extensions the client did not ask for.
-/
def server_uses_a_suitable_certificate : Prop :=
  LeanTLS.Requirements.Spec.T43_server_identity ∧
  LeanTLS.Requirements.Spec.T43_refuse ∧
  LeanTLS.Requirements.Spec.T43_chain_info ∧
  LeanTLS.Requirements.Spec.T47_certificates_sni

end LeanTLSSpec
