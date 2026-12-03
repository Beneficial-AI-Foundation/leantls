# Correctness

## What is proved here

- **Encryption** (`Encryption.lean`): ChaCha20-Poly1305 decryption inverts encryption; ChaCha20
  inverts itself; the ciphertext is 16 bytes longer than the plaintext; the fast 26-bit-limb
  Poly1305 that the compiled code runs (through `@[csimp]`) equals the RFC 8439 definition for
  every key and message.
- **Records** (`Records.lean`): a protected TLS record opens to exactly the content and type
  that were sealed; inner-plaintext padding and handshake framing round-trip.
- **Byte encoding** (`ByteEncoding.lean`): 1-, 2- and 3-byte big-endian encodings round-trip.
- **Sizes** (`Sizes.lean`): hash, HMAC, HKDF and traffic-key lengths; SHA-2 padding fills whole
  blocks; X25519 clamping and the range of the ladder's result.
- **Known answers** (`KnownAnswers.lean`): the official test vectors of FIPS 180-4, RFC 4231,
  RFC 5869, RFC 7748, RFC 8439 and RFC 6979, the X25519 key exchange of the RFC 8448 trace, the
  P-256/P-384 base points and certificate dates. All of them are checked by Lean's kernel
  (`decide +kernel`), so they do not trust the compiler.
- **Handshake messages** (`HandshakeMessages.lean`): the server parses the client's ClientHello
  and the client parses the server's ServerHello (worked example).
- **Browser** (`Browser.lean`): chunked transfer decoding inverts encoding (for all inputs).

Some of these specs are used by the proofs of others; those are in `SECONDARY_SPECS/` (see
`SPEC/DEPENDENCIES.md`).

## Open obligations (wanted, not proved)

- **Worked examples that only trust the compiler.** These are checked by `lake build` with
  `native_decide`, which adds the axiom `Lean.ofReduceBool` (it trusts Lean's compiler), so they
  are tests, not specs: the RFC 8448 key schedule, traffic keys, Finished messages, application
  secrets and message parsing (`Vectors/RFC8448.lean`); the P-256/P-384 group orders and P-256 key
  agreement (`Vectors/Signatures.lean`, `Vectors/X509.lean`); the browser's URL, HTTP and HTML
  examples (`Vectors/Examples.lean`, which work on `String`s that the kernel does not evaluate).
  Under `decide +kernel` the RFC 8448 file did not finish within 40 minutes.

- **The hash and cipher functions equal the standards for all inputs.** SHA-256, SHA-384/512,
  HMAC, HKDF, ChaCha20 and X25519 are checked against the official test vectors only; there is no
  independent mathematical specification to prove them equal to (except Poly1305, see above).
- **The key schedule equals RFC 8446 §7 for all inputs.** Checked on the RFC 8448 trace only.
- **Parsers are inverse to the builders for all inputs** (ClientHello/ServerHello/Certificate),
  beyond the framing round-trips and the worked examples.
- **URL resolution and HTML rendering for all inputs** (RFC 3986 §5.2, the HTML subset): worked
  examples only, apart from the dot-segment properties under Security.
- **Not implemented, so not proved:** `TLS_AES_128_GCM_SHA256`, session resumption, client
  certificates, HelloRetryRequest on the server side.
