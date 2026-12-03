# Security

## What is proved here

- **Encryption** (`Encryption.lean`): decryption accepts a message only when its 16-byte
  authentication tag matches the tag computed over it (`openMsg_some_tag`).
- **Certificates** (`Certificates.lean`): a wildcard certificate name covers exactly one extra
  label, never the bare parent domain, and `*.<tld>` matches nothing (for all inputs).
- **Untrusted input** (`UntrustedInput.lean`): every DER element the certificate parser returns
  lies inside the received buffer, after its header (`tlv_bounds`, for all inputs).
- **Server handshake** (`ServerHandshake.lean`): when the server accepts a ClientHello, the client
  offered TLS 1.3, ChaCha20-Poly1305 and the certificate's signature scheme, and the key share is
  one the client sent with the right size; without TLS 1.3 on offer the answer is the
  `protocol_version` alert; a loaded certificate/key pair always belongs together (for all inputs).
- **Browser links** (`BrowserLinks.lean`): a resolved URL path never contains `..` or `.`
  segments, so links cannot climb above `/` (for all inputs).

Some of these specs are used by the proofs of others; those are in `SECONDARY_SPECS/` (see
`SPEC/DEPENDENCIES.md`).

## Open obligations (wanted, not proved)

- **Worked examples that only trust the compiler.** `PROOF/LeanTLSProofs/Vectors/X509.lean` and
  `Signatures.lean` check, with `native_decide`, a real example.com chain (accepted; rejected for a
  wrong host, two labels, after expiry, without roots, with a flipped signature bit), nine RFC 6125
  hostname cases, the RFC 8448 CertificateVerify, and OpenSSL-made ECDSA/RSA signatures (accepted,
  and rejected when tampered). `lake build` checks them, but `native_decide` adds the axiom
  `Lean.ofReduceBool` (it trusts Lean's compiler), so they are tests, not specs. Moving them to
  `decide +kernel` needs kernel-friendly versions of the String and signature code (a first try
  on the RFC 8448 trace ran out of a 40-minute budget).

- **Certificate validation for all inputs.** `X509.validate` (chain building, signatures,
  validity period, CA constraints, hostname) is checked on worked examples only. There is no
  theorem that every accepted chain leads to a trusted root and names the host.
- **The client and server handshakes as a whole.** The IO code in `CODE/LeanTLS/Client.lean` and
  `CODE/LeanTLS/Server.lean` (which messages are accepted in which order, that both Finished MACs
  are checked, that `--insecure` is the only way to skip certificate checks) has no spec.
- **Cryptographic security.** Nothing here proves that ChaCha20-Poly1305, X25519, ECDSA or RSA
  are hard to break; that is assumed, as everywhere. The signature verifiers are checked on
  worked examples, not proved equal to the standards for all inputs.
- **Side channels.** The arithmetic is not constant-time, and nothing proves otherwise.
- **Not implemented, so not proved:** revocation (CRL/OCSP), name constraints, IP-address hosts.
- **No connection to the outside except the one asked for.** No spec states that the programs
  connect only to the host the user named (plus the redirects `lbrowse` follows).
