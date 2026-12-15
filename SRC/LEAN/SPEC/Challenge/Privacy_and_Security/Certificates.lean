import Challenge.Definitions.LeanTLSSpec.SPECS_FOR_HUMANS.PrivacyAndSecurity.Certificates

namespace LeanTLSProofs

/-- A certificate chain is accepted only if it links the server's certificate, through CA certificates valid at the current time, to one of the trusted root certificates, with the name constraints of every CA on the way respected; the server's certificate must be X.509 version 3. Extra certificates and any order are handled: if a valid path exists among the certificates the server sent, and the server's own certificate is acceptable for the host name, the chain is accepted. -/
theorem accepted_chain_leads_to_trusted_root : LeanTLSSpec.accepted_chain_leads_to_trusted_root := sorry

/-- Every certificate signature that chain checking accepts is a valid RSA (PKCS#1 v1.5 or PSS) or ECDSA (P-256, P-384, P-521) signature by the issuer's key, as RFC 8017 and SEC 1 define it; MD5 and SHA-1 signatures are never accepted. For P-521 this is stated on condition that the curve's group order passes the Fermat test, which follows from the separately proved fact that the order is prime. -/
theorem certificate_signatures_are_valid : LeanTLSSpec.certificate_signatures_are_valid := sorry

/-- Certificates are read strictly: the reader accepts exactly the valid DER encodings, so a certificate cannot be read in two ways, and the extensions trust depends on (basic constraints, key usage, alternative names, extended key usage, name constraints) must be well-formed. An accepted RSA key has a modulus of 1024 to 8192 bits and an odd exponent from 3 up to 2^32, and an accepted EC key is a P-256 or P-384 point on the curve. -/
theorem certificates_are_read_strictly : LeanTLSSpec.certificates_are_read_strictly := sorry

end LeanTLSProofs
