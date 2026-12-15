import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Privacy & Security: How the client decides to trust a certificate

Primary specs (shown on veriapps.org; `specs.csv` is generated from these docstrings).
Each is the conjunction of the secondary specs it rests on; the proof of the same name is
in `SRC/LEAN/PROOFS/LeanTLSProofs/PrivacyAndSecurity/Certificates.lean`.
-/

namespace LeanTLSSpec

/--PRIMARY SPEC
A certificate chain is accepted only if it links the server's certificate, through CA
certificates valid at the current time, to one of the trusted root certificates, with the name
constraints of every CA on the way respected; the server's certificate must be X.509 version 3.
Extra certificates and any order are handled: if a valid path exists among the certificates the
server sent, and the server's own certificate is acceptable for the host name, the chain is
accepted.
-/
def accepted_chain_leads_to_trusted_root : Prop :=
  LeanTLS.Requirements.Spec.T40_path ∧
  LeanTLS.Requirements.Spec.T66_names ∧
  LeanTLS.Requirements.Spec.T84_any_order ∧
  LeanTLS.Requirements.Spec.T54_x509v3

/--PRIMARY SPEC
Every certificate signature that chain checking accepts is a valid RSA (PKCS#1 v1.5 or PSS) or
ECDSA (P-256, P-384, P-521) signature by the issuer's key, as RFC 8017 and SEC 1 define it; MD5
and SHA-1 signatures are never accepted. For P-521 this is stated on condition that the curve's
group order passes the Fermat test, which follows from the separately proved fact that the order
is prime.
-/
def certificate_signatures_are_valid : Prop :=
  LeanTLS.Requirements.Spec.T68_cert_signatures ∧
  LeanTLS.Requirements.Spec.T41_sig_algs ∧
  LeanTLS.Requirements.Spec.T44_client_verifies

/--PRIMARY SPEC
Certificates are read strictly: the reader accepts exactly the valid DER encodings, so a
certificate cannot be read in two ways, and the extensions trust depends on (basic constraints,
key usage, alternative names, extended key usage, name constraints) must be well-formed. An
accepted RSA key has a modulus of 1024 to 8192 bits and an odd exponent from 3 up to 2^32, and
an accepted EC key is a P-256 or P-384 point on the curve.
-/
def certificates_are_read_strictly : Prop :=
  LeanTLS.Requirements.Spec.T35_der ∧
  LeanTLS.Requirements.Spec.T36_certificate ∧
  LeanTLS.Requirements.Spec.T37_extensions ∧
  LeanTLS.Requirements.Spec.T38_keys

end LeanTLSSpec
