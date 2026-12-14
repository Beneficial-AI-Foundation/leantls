import Challenge.Definitions.LeanTLSSpec.SPECS_FOR_HUMANS.PrivacyAndSecurity.ServerKeys

namespace LeanTLSProofs

/-- The server loads only a private key that is a well-formed PKCS#1, SEC 1 or PKCS#8 key in strict PEM whose parts are consistent with each other, and only if it matches the server's certificate; every CertificateVerify signature is checked with the public key before it is sent. Whether the two secret numbers of an RSA key are really prime is not checked. -/
theorem server_private_keys_are_checked_on_load : LeanTLSSpec.server_private_keys_are_checked_on_load := sorry

/-- The server picks, among the certificates the application offers for the requested name, one whose key can sign with a scheme the client accepts and whose certificate allows signing, preferring chains signed with algorithms the client listed and avoiding SHA-1 wherever an alternative exists. For lack of a certificate it refuses the handshake only when no offered certificate is acceptable, and it sends its own certificate first, with no certificate extensions the client did not ask for. -/
theorem server_uses_a_suitable_certificate : LeanTLSSpec.server_uses_a_suitable_certificate := sorry

end LeanTLSProofs
