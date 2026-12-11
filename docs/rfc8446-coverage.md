# RFC 8446 coverage of LeanTLS

This is our reading of RFC 8446 against the code on branch `spec/rfc8446`. It is not an
independent formalisation of TLS 1.3. The per-sentence table is
[`rfc8446-musts.csv`](rfc8446-musts.csv) and the theorems are in
[`LeanTLS/Requirements.lean`](../LeanTLS/Requirements.lean) (T1–T26).

## How the table was made

- Every sentence of RFC 8446 containing MUST, MUST NOT, SHALL, SHALL NOT or REQUIRED: 318 rows.
  Row 250 repeats row 249 and row 291 repeats row 290, because the RFC says them twice. Some rows
  begin mid-list, as in the RFC.
- Five extra rows (D1–D5) cover normative formulas that have no MUST keyword: the record nonce,
  HkdfLabel, the key schedule, Finished `verify_data` and the CertificateVerify content.
- **role** is client, server or both. **applicability** is `applicable` or `N/A: reason`, for
  features LeanTLS does not have: PSK/resumption, 0-RTT, client certificates, post-handshake
  authentication, TLS 1.2 and earlier (which are only refused), rsa_pss_pss, FFDHE, exporters, and
  sentences addressed to IANA, middleboxes or future specifications.
- **status** means:
  - `proved`: theorems in `Requirements.lean` cover what the sentence asks of LeanTLS's role,
    about the function the connection code actually calls.
  - `implemented-not-proved`: the code does it, but the behaviour lives in IO, or the theorem
    covers only part of the sentence (the notes column says which part).
  - `not-implemented`: the code does not do it.
- **bug_fixed** = `yes` marks rows the code at `bf4f749` violated; this branch fixes them. The
  first commit of the branch has the CSV at the bf4f749 baseline.

## Counts (MUST-level sentences, rows 1–318)

| | count |
|---|---|
| total sentences | 318 |
| N/A | 121 |
| applicable | 197 |
| proved | 113 |
| implemented, not proved | 75 |
| not implemented | 9 |
| rows that were violated at bf4f749 and are fixed now | 45 |
| distinct code defects fixed | 24 |
| normative definitions (D1–D5), all proved | 5 |

Every proof is kernel-checked. There is no `sorry`, no `native_decide` and no new axiom
(`#print axioms` on every T-theorem lists only `propext`, `Quot.sound` and `Classical.choice`).

## Code defects found and fixed (RFC section)

Client:
- `legacy_session_id_echo` was not checked (§4.1.3).
- There was no downgrade-sentinel check (§4.1.3).
- HelloRetryRequest checks were missing (§4.1.4, §4.2.8):
  - version, session id, cipher suite and compression;
  - the HRR group must be ours but not the one already sent;
  - an HRR that leaves the ClientHello unchanged must be refused;
  - the suite and group must stay the same in the ServerHello.
- A cookie-only HelloRetryRequest made the client create a new share or fail (§4.1.2).
- Unsolicited or forbidden extensions in ServerHello, HelloRetryRequest and EncryptedExtensions
  were accepted, and so were duplicate extensions (§4.2, §4.3.1).
- The encrypted server flight was accepted in any order, and EncryptedExtensions could be skipped
  (§4, Appendix A).
- An empty or malformed Certificate silently became an empty list (§4.4.2.4), and a non-empty
  certificate_request_context was accepted (§4.4.2).
- Handshake bytes after ServerHello or after the server Finished, in the same record, were taken as
  the next message (§5.1).

Both sides:
- Plaintext records of up to 2^14+256 bytes were accepted (§5.1), and inner plaintext over
  2^14+1 bytes was not refused (§5.4).
- change_cipher_spec content was not checked, and CCS was accepted after the handshake (§5).
- Empty handshake and alert fragments were accepted (§5.1, §5.4).
- A KeyUpdate with request_update ≥ 2 was accepted, and data after a KeyUpdate in its record was
  accepted (§4.6.3, §5.1).
- Sequence-number wrap was not guarded (§5.3).
- After a fatal error the connection could still send and read (§6).
- EOF without close_notify was reported as a clean end of data (§6.1). Now `Conn.read` returns
  `none` **only** after a real close_notify. Every other end throws: EOF (`truncationError`), bad
  record MAC, any other alert, a decode error. The server's `read` follows the same rule.

Server:
- The compression methods were ignored (§4.1.2), and `legacy_version` 0x0300 was accepted (D.5).
- A missing signature_algorithms, a missing supported_groups or key_share, or one without the
  other, was not refused with missing_extension (§4.2.3, §9.2).
- pre_shared_key without psk_key_exchange_modes was not refused (§4.2.9).
- A share for a group not in supported_groups could be answered (§4.2.8).
- Data after the ClientHello or the client Finished in the same record was accepted (§5.1).

## The most important things not proved or not implemented

Not implemented:
- **§4.1.1 (row 9):** the server never sends a HelloRetryRequest. A client whose key_share holds
  neither X25519 nor P-256 gets handshake_failure, even when supported_groups overlaps.
- **§9.1 (row 265):** TLS_AES_128_GCM_SHA256 is a MUST, but only
  TLS_CHACHA20_POLY1305_SHA256 is implemented.
- **§4.4.2 (rows 149–151):** when it receives a CertificateRequest, the client aborts instead of
  sending an empty Certificate.
- **§4.2.3, §4.4.2.2 (rows 80, 166–168):** the server does not check that its own configured
  chain uses signature algorithms the client offered, or the keyUsage of its own certificate.

Implemented but not proved:
- **The IO.** What is proved is the pure decision functions that the connection code calls:
  - `helloStep`, `flightStep`, `checkCertVerify`, `checkFinished`, `readStep`,
    `postHandshake`, `Dir.seal`/`Dir.open` in Client.lean;
  - `serverChoice`, `serverFlight`, `checkFirstMessage`, `checkClientFinished` in
    ServerMessages.lean and Server.lean.

  That the IO calls them correctly is visible in the code but not proved. This covers:
  - sending the second ClientHello;
  - installing keys after Finished and after KeyUpdate;
  - refusing further I/O after a fatal error;
  - dropping the compatibility CCS;
  - the alerts the server sends.
- **The correctness of the cryptographic primitives** (ChaCha20-Poly1305, SHA-256, HMAC/HKDF,
  X25519, P-256, RSA-PSS). They are checked by test vectors elsewhere, not here. The theorems in
  this file treat them as given functions.
- **KeyUpdate** has not been tested against a live peer.

## Known gaps outside this branch's files

These belong to other branches or files and are listed here so they are not lost:
- **X.509 `pathLenConstraint` off by one:** owned by fix/x509.
- **Wildcard host matching:** only the label count is proved, not the full matcher
  (fix/x509).
- **Certificate chain validation is not proved.** T15 proves the client only connects if
  `X509.validate` accepted the chain and the CertificateVerify verified under the resulting leaf
  key. What `validate` checks is not specified here.
- **LeanBrowse:**
  - truncated bodies (fix/browse now relies on the read contract above);
  - terminal escape codes from page content;
  - a looping CA chain (DoS).
- **Behaviour change:** servers that close TCP without close_notify (www.google.com does) now
  give a truncation error in tlsget instead of a silently accepted body.
