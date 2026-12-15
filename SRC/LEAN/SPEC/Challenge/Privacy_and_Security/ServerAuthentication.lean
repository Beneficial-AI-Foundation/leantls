import Challenge.Definitions.LeanTLSSpec.SPECS_FOR_HUMANS.PrivacyAndSecurity.ServerAuthentication

namespace LeanTLSProofs

/-- The client completes a handshake only after the server has sent, in order, EncryptedExtensions (and optionally a request for a client certificate), a non-empty certificate chain, a valid signature over the handshake made with that certificate's key (ECDSA P-256/P-384 or RSA-PSS), and a correct Finished message. Unless the caller switches certificate checking off, the chain must also pass validation for the requested host name at the current time. A chain that fails is refused with bad_certificate, and a signature or Finished that does not verify with decrypt_error. -/
theorem client_connects_only_to_authenticated_server : LeanTLSSpec.client_connects_only_to_authenticated_server := sorry

/-- Only TLS 1.3 is ever negotiated, by the client and by the server. A server reply that offers TLS 1.2 or older is refused: with illegal_parameter when it carries the downgrade marker of RFC 9846 §4.2.3, and with protocol_version otherwise. -/
theorem only_tls13_is_negotiated : LeanTLSSpec.only_tls13_is_negotiated := sorry

end LeanTLSProofs
