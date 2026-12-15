import Challenge.Definitions.LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.ServerHandshake

namespace LeanTLSProofs

/-- The server goes on with a ClientHello only if it offers TLS 1.3 and a cipher suite, signature scheme and key-share group the server supports, with a key share of the right length, no repeated extensions and no compression; otherwise it refuses with the alert RFC 9846 names. Cipher suites and extensions it does not know are ignored, and if the client's key share is for a group it cannot use, it asks once, with a HelloRetryRequest, for one it can. -/
theorem server_accepts_only_valid_client_hello : LeanTLSSpec.server_accepts_only_valid_client_hello := sorry

/-- The server sends its messages in the order RFC 9846 sets: ServerHello (after a HelloRetryRequest if one was needed), then, encrypted, EncryptedExtensions, its certificate chain, a CertificateVerify signature and Finished, each in the form the RFC requires. It expects the client's messages in RFC order too, refusing anything else with unexpected_message. -/
theorem server_messages_follow_rfc : LeanTLSSpec.server_messages_follow_rfc := sorry

end LeanTLSProofs
