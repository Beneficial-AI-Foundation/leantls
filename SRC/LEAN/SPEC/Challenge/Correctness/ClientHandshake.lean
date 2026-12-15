import Challenge.Definitions.LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.ClientHandshake

namespace LeanTLSProofs

/-- The client's first message (ClientHello) offers only what RFC 9846 allows: TLS 1.3 only, the cipher suites ChaCha20-Poly1305 and AES-128-GCM, the groups X25519 and P-256, no MD5, SHA-1, SHA-224 or DSA signature schemes, and a server name only for host names, never for IP addresses. After a HelloRetryRequest the second ClientHello changes only the key share and the cookie. -/
theorem client_hello_follows_rfc : LeanTLSSpec.client_hello_follows_rfc := sorry

/-- The client accepts a ServerHello only if it selects TLS 1.3, echoes the client's session id, picks a cipher suite and key-share group the client offered, uses no compression and carries only allowed extensions, each once. A second HelloRetryRequest, or one that would change nothing, is refused, and after a HelloRetryRequest the handshake transcript holds the hash of the first ClientHello, as RFC 9846 §4.1 says. -/
theorem client_checks_server_hello : LeanTLSSpec.client_checks_server_hello := sorry

/-- The server's certificate message must hold at least one certificate, an empty request context and no certificate extensions; otherwise the handshake stops with decode_error, illegal_parameter or unsupported_extension. A request for a client certificate is checked (signature algorithms present, no repeated or disallowed extensions), and the client, which has no certificate, answers it with an empty certificate message before its Finished. -/
theorem client_handles_the_server_flight : LeanTLSSpec.client_handles_the_server_flight := sorry

end LeanTLSProofs
