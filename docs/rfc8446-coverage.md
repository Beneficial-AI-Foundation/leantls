# RFC 8446 coverage of LeanTLS

This is our reading of RFC 8446 against the code. It was made on branch `spec/rfc8446` and
carried into `integrate/hardening`, which merges it with fix/x509, fix/keys and fix/browse (see the
last section). It is not an independent formalisation of TLS 1.3. The per-sentence table is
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

Every proof in `Requirements.lean` is kernel-checked. There is no `sorry`, no `native_decide` and
no new axiom (`#print axioms` on every T-theorem lists only `propext`, `Quot.sound` and `Classical.choice`).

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

## Gaps owned by the other branches, after the merge

The branch listed these gaps in files it did not own. `integrate/hardening` merges fix/x509,
fix/keys and fix/browse; this is what is now proved and what is still only tested. The counts and
statuses above are unchanged: a row is `proved` only when a theorem in `Requirements.lean`
covers it, and none of the theorems below is restated there.

- **X.509 `pathLenConstraint` off by one:** fixed. Proved for all inputs:
  `X509.validate_pathLen`, `pathLen_at`, `pathLenOk_iff` (the CA with `k` intermediates below it
  has `pathLen ≥ k`, RFC 5280 §4.2.1.9). Tested: OpenSSL-made chains Root → A(pathLen 0) → B(CA) →
  leaf rejected, Root → A(pathLen 0) → leaf accepted (`Spec/X509.lean`, `native_decide`).
- **Wildcard host matching:** proved for all inputs: `X509.hostMatches_iff` states the whole
  matcher (one non-empty leftmost label for `*`, at least two labels after it, ASCII lowercasing,
  one trailing dot dropped; IP hosts are compared like DNS names). Names with an empty label after
  `*` are now rejected.
- **Certificate chain validation:** proved for all inputs: `X509.validate_sound` (an accepted
  chain is a `ValidPath`: leaf first, validity, no unknown critical extension, serverAuth, host
  name, each certificate signed by the next one's key, issuers are CAs with keyCertSign and enough
  pathLen, top certificate is or is signed by a trusted root). With T15 this means the client
  connects (unless `insecure`) only to a server whose chain is a `ValidPath`. Still not proved: signature verification
  itself (a black box in `validate_sound`; `Spec/KeysProps.lean` proves that accepted ECDSA,
  PKCS#1 v1.5 and RSA-PSS signatures pass the checks of SEC1 §4.1.4 and RFC 8017, not that the
  curve and modular arithmetic are the group laws), revocation (not implemented) and name constraints (rejected).
- **Looping CA chain (DoS):** fixed and proved: `X509.validate_sigChecks` bounds path building
  to `9 · (8 + R)` signature checks for `R` roots, whatever the server sends. Tested: eight
  mutually issuing CA certificates are rejected quickly (`Spec/X509.lean`).
- **LeanBrowse truncated bodies:** fixed and proved on the browser side, relying on the read
  contract above (T9): `parseResponse_content_length`, `parseResponse_chunked`,
  `Chunked.decodeRest_truncated` (a short or unterminated body is an "incomplete page"),
  `finishRead_broken` (a broken read is never a page), and the close_notify rule of the read loop:
  `framing_complete_shown`, `readLoopStep_broken_incomplete`, `closeDelimited_not_complete`.
  Not proved: that `tlsReadResponse`/`recvAll` (IO) run `readLoopStep` as written.
- **Terminal escape codes from page content:** fixed and proved: `Html.render_no_control`,
  `Term.Doc.plain_ok`, `Term.Doc.ansi_ok`, `Term.seg_no_newline`, `screen_safe`, `dump_safe`. Not
  proved: that the IO prints only through `Term.emit`/`Term.emitErr` (checked by reading
  `LBrowse.lean`).
- **Behaviour for servers that close TCP without close_notify** (www.google.com does): `lbrowse`
  shows the page when its HTTP framing (Content-Length, or the chunked last chunk and trailer
  section) says it is complete, because it stops reading at that point; an EOF before that point,
  or for a close-delimited body, is a truncation ("incomplete page"). This is the application's
  decision that RFC 8446 §6.1 and RFC 9112 §9.8 leave open. `tlsget`, which does not parse HTTP,
  prints what arrived and exits with code 3 ("may be complete or truncated").
- **Rows with new supporting theorems outside `Requirements.lean`** (status not changed):
  row 107 (§4.2.8.2, P-256 public values on the curve): ECDH decodes the peer's share with
  `EC.Curve.decodePoint`, and `decodePoint_sound` proves it returns only affine points on the
  curve; rows 70 and 266 (key type and signature support): `identity_ofPem_matches`,
  `Sign.certVerify_verifies` and the verification soundness theorems in `Spec/KeysProps.lean`;
  row 155 (leaf first): `validate_sound` takes the first certificate sent as the leaf. None of
  these proves that the IO calls the function on the right bytes, which is why the rows stay
  `implemented-not-proved`.
