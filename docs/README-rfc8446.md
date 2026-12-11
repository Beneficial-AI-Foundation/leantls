# Proposed README text: RFC 8446 requirements

README.md is not edited on this branch. The text below is proposed for README.md. It is meant
to go into "What's proved", after the "For all inputs" list and before "Specs".

---

**RFC 8446 requirements as theorems** (`LeanTLS/Requirements.lean`; table in
`docs/rfc8446-musts.csv`; counts and gaps in `docs/rfc8446-coverage.md`):

The MUST-level sentences of RFC 8446 that apply to LeanTLS are stated as theorems, T1–T26, about
the pure functions the client and server connection code calls. Each theorem's docstring quotes
the RFC sentence. Of the 318 MUST-level sentences:
- 121 do not apply: PSK, 0-RTT, client certificates, TLS 1.2, and similar features LeanTLS does
  not have.
- 113 are proved.
- 75 are implemented but not proved, mostly because the behaviour is in IO.
- 9 are not implemented. These include TLS_AES_128_GCM_SHA256 and the server sending a
  HelloRetryRequest.

Some highlights, all for every input:
- **Record layer:**
  - The nonce is `iv XOR seq` (T1).
  - Each direction has its own sequence number, which starts at 0, increases by one per record,
    and refuses to wrap, so no nonce repeats (T2).
  - Length limits give record_overflow (T3).
  - Plaintext is released only if the Poly1305 tag equals the recomputed one, byte for byte (T4).
  - Inner-plaintext, change_cipher_spec and empty-fragment rules hold (T5–T8).
- **Closure:** `Conn.read` returns `none` only after an authenticated close_notify. EOF
  without close_notify is a distinct truncation error (T9, §6.1).
- **Client handshake:**
  - A ServerHello or HelloRetryRequest is accepted only after the version, session id, cipher
    suite, compression and extension checks, and the downgrade-sentinel and HRR rules (T12–T14,
    T19).
  - The client reaches the connected state only on EncryptedExtensions, Certificate,
    CertificateVerify, Finished, in that order (T15). On that path:
    - the chain was non-empty and validated;
    - the CertificateVerify verified under the leaf key, over the right transcript, with an
      RSA-PSS or ECDSA scheme;
    - the Finished equals `HMAC(finished_key, transcript hash)` (T15–T18).
- **Server:**
  - `serverChoice` accepts only a well-formed TLS 1.3 ClientHello whose offer includes our suite,
    our signature scheme and a usable key share (T23).
  - The flight is EncryptedExtensions, Certificate, CertificateVerify, Finished, signed with the
    negotiated scheme (T24, T25).
  - Only a correct client Finished completes the handshake (T26).
- **Key schedule:** HKDF-Expand-Label and the key schedule match the RFC 8446 §7 formulas
  (T10, T11).

What these theorems do not say:
- **The IO is not verified.** It is visible in the code that the connection code calls these
  functions and acts on their answers, but that is not proved.
- **The cryptographic primitives are taken as given.** Their test vectors are the specs listed
  below.
- **X.509 chain validation is a separate function** whose properties are not proved here.

---

Also proposed:
- In "Not done yet": add "Server: answers handshake_failure instead of a HelloRetryRequest when
  the client's key_share has no X25519/P-256 entry (RFC 8446 §4.1.1)" and "Client: aborts on a
  CertificateRequest instead of sending an empty Certificate (§4.4.2)".
- In "Use LeanTLS as a library", after the `connect` paragraph: "`c.read` returns `none` only
  after the server's close_notify; a connection closed without one throws `truncationError`
  (RFC 8446 §6.1)."
- The header of `LeanTLS/Client.lean` no longer says "Thin IO shell around the verified pure
  core". It now separates the pure core, which has the theorems, from the IO shell, which does
  not.
