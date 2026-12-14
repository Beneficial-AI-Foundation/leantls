# RFC 9846 coverage of LeanTLS

RFC 9846 obsoletes RFC 8446. This is our reading of RFC 9846 against the code, made on
`integrate/p3`. It is not an independent formalisation of TLS 1.3. The per-sentence table is
[`rfc9846-musts.csv`](rfc9846-musts.csv); the theorems are in
[`LeanTLS/Requirements.lean`](../LEAN/PROOFS/LeanTLS/Requirements.lean),
[`Requirements/Srv.lean`](../LEAN/PROOFS/LeanTLS/Requirements/Srv.lean) (T42–T48),
[`Requirements/Engine.lean`](../LEAN/PROOFS/LeanTLS/Requirements/Engine.lean) (T69–T75),
[`Requirements/Prim.lean`](../LEAN/PROOFS/LeanTLS/Requirements/Prim.lean) (T76–T79, T84, T85),
[`Requirements/CT.lean`](../LEAN/PROOFS/LeanTLS/Requirements/CT.lean) (T86–T92),
[`Requirements/Rfc9846.lean`](../LEAN/PROOFS/LeanTLS/Requirements/Rfc9846.lean) (T93–T105) and
[`LeanTLSMath/Requirements.lean`](../LEAN/PROOFS/LeanTLSMath/Requirements.lean) (T80–T83); the index is
[`requirements-index.md`](requirements-index.md). The RFC 8446 table
[`rfc8446-musts.csv`](rfc8446-musts.csv) and the history below are kept; they use RFC 8446's
section numbers.

## How the table was made

- Every sentence of the RFC 9846 text containing MUST, MUST NOT, REQUIRED, SHALL or SHALL NOT,
  extracted from the text again (not from the RFC 8446 table): 331 rows, numbered in order, with
  RFC 9846's section numbers (8446's §4.1.x is §4.2.x, §4.2.x is §4.3.x, §4.3 is §4.4, §4.4.x is
  §4.5.x, §4.5 is §4.6, §4.6.x is §4.7.x; Appendix D is E, E is F; the new §4.1 is the transcript
  hash). D1–D5 (normative formulas without a MUST keyword) are carried over.
- Each row was matched to the RFC 8446 row with the same requirement (`rfc8446_row`) and marked
  `change_vs_8446`: `unchanged` (same sentence), `editorial` (reworded, same requirement), `new`
  (no 8446 counterpart) or `changed` (the requirement differs). Unchanged and editorial rows keep
  the 8446 row's status and theorems; new and changed rows were read and proved again.
- **role**, **applicability** and **status** mean what they meant for RFC 8446 (below).

## Counts (rows 1–331)

| | count |
|---|---|
| total sentences | 331 |
| N/A | 111 |
| applicable | 220 |
| proved | 219 |
| implemented, not proved | 1 (row 57, client side) |
| not implemented | 0 |
| unchanged / editorial / new / changed vs RFC 8446 | 261 / 45 / 18 / 7 |
| normative definitions (D1–D5), all proved | 5 |

RFC 8446 rows with no RFC 9846 row: 37 (TLS 1.1 downgrade sentinel; TLS 1.1 is now forbidden),
165, 170, 171 (merged into §4.5.2.2's single list for certificates sent by client or server),
181 (no longer a MUST sentence of its own; RSASSA-PSS is the only RSA CertificateVerify scheme
LeanTLS offers or accepts, T17), 250, 291 (duplicates in 8446), 290 (IANA), 306 (merged into
row 319).

## New and changed sentences

| row | § | change | status | how |
|---|---|---|---|---|
| 1 | 1 | new | n/a | N/A (addressed to application protocols) |
| 2 | 1.2 | new | n/a | N/A (summary of changes; the requirement itself is row 256) |
| 19 | 4.2.2 | new | proved | `checkClientHello` now refuses any legacy_version other than 0x0303 with protocol_version (was: refuse ≤ 0x0300); T94, T45_legacy_version |
| 30 | 4.2.3 | new | proved | `checkHelloCommon` refuses a ServerHello legacy_version other than 0x0303 with protocol_version; T94 |
| 36 | 4.2.3 | new | proved | ServerHello compression ≠ 0 → illegal_parameter (already in the code); T102 |
| 42 | 4.2.3 | changed | n/a | N/A (TLS 1.2 downgrade sentinel; LeanTLS refuses TLS 1.2) |
| 56 | 4.3 | new | proved | senders: every extension LeanTLS builds is exactly its structure (T22, T25, T25b, T24) |
| 57 | 4.3 | new | implemented-not-proved | server: every ClientHello extension body goes through `Parser.run`, which refuses leftovers (`chExt_parsed`, `parser_leftover`, `applyCHExts_error`, T70); client: ServerHello/EncryptedExtensions bodies by reading → implemented-not-proved |
| 101 | 4.3.7 | new | proved | supported_groups is exactly [X25519, P-256]; T103 |
| 107 | 4.3.8 | new | proved | key shares come from fresh random draws, nothing is kept between connections; T93 |
| 108 | 4.3.8 | new | proved | no state between connections, so a repeated peer share cannot be refused; T93 |
| 158 | 4.4.2 | changed | n/a | N/A (client certificates) |
| 180 | 4.5.1.2 | changed | proved | reworded SHA-1 fallback rule; T43_server_identity, T43_refuse unchanged |
| 198 | 4.7.1 | new | proved | the client ignores NewSessionTicket (`postHandshake true 4 = .ignore`); T95 |
| 217 | 4.7.3 | new | proved | new `kuRequested` flag: update_requested is not sent again until the peer's KeyUpdate; T97 |
| 220 | 4.7.3 | new | proved | new `kuSent` counter and `maxKeyUpdates` = 2^48 − 4: `keyUpdateOp` aborts at the limit; T97 |
| 221 | 4.7.3 | new | proved | KeyUpdate epoch counted in `kuSent`; T97, T32 |
| 222 | 4.7.3 | new | proved | an update_requested KeyUpdate is answered once, below the limit; T97 |
| 256 | 5.5 | changed | proved | new `keyRecordLimit` = 2^24: `Dir.seal` refuses beyond it and `writeOp` sends a KeyUpdate before a write would reach it; T96 proves no key protects more than 2^24 records |
| 257 | 5.5 | new | n/a | N/A (0-RTT) |
| 265 | 6.1 | new | proved | `alertBody` sends close_notify (and user_canceled) at level warning (1), every other alert fatal; T98 |
| 266 | 6.1 | new | proved | `alertRecord` appends close_notify after user_canceled; a received user_canceled is ignored (`readStep` → `userCanceled`); T98 |
| 319 | E.5 | changed | proved | TLS 1.0/1.1 now MUST NOT be negotiated: only TLS 1.3 is offered and accepted; T94 |
| 322 | E.5 | changed | proved | 0x0303 sent in ClientHello and ServerHello (unchanged code); T22, T25 |
| 323 | E.5 | changed | proved | other legacy versions refused with protocol_version; T94 |

Also new in RFC 9846 without a row of their own: `general_error` (117) is known (`alertName`,
T99); the ClientHello extension block must be at least 7 bytes (the server's parser refuses a
shorter one, T100) and a CertificateRequest's may be empty (T100); the transcript hash after a
HelloRetryRequest (§4.1, T101: only SHA-256 suites, no PSK, so the PSK/HRR hash question does
not arise); a second HelloRetryRequest is answered with unexpected_message (T102). Exporters
(§7.5) are N/A: LeanTLS has no exporter interface.

Behaviour changed for RFC 9846, and the theorems about it restated to the new behaviour (none
weakened to make a proof go through): the server and client refuse legacy_version ≠ 0x0303
(T23b, T45_legacy_version, T47_missing_extension now take or state the 0x0303 rule instead of
"above 0x0300"); `Dir.seal` refuses at `keyRecordLimit` = 2^24 instead of 2^64 (T2_seal,
T2_seal_none, T2_writes, T7_alert_sealed, T32, T33 state `seq < keyRecordLimit`; T2_no_nonce_reuse
is unchanged); a received KeyUpdate is answered only below the KeyUpdate limit and clears the
outstanding request (T32 takes `kuSent < maxKeyUpdates`; `onKeyUpdate_eq`, T75 state the new
program); a sent user_canceled is followed by close_notify (T7_alert_sealed and T33 take
`a ≠ 90`; `T7_alert_sealed_user_canceled` and T98 cover 90).

Not proved by a whole-program invariant: that `kuSent` changes only in `keyUpdateOp` (by reading
the code; T97 is about `keyUpdateOp` itself). user_canceled is sent at level warning (RFC 9846
§6.1 says it is "generally" a warning alert).

## Private keys (T104, T105)

T104: the RSA key loader's check is sound (`n = p·q`, `p ≠ q`, `e·d ≡ 1 mod lcm(p−1, q−1)`, CRT
values consistent), and every signature is verified before it is sent. T83 still assumes that
`p` and `q` are prime; proving primality at load time is not feasible (a Pratt certificate needs
the factorisation of `p − 1`, which the key file does not carry; an ECPP certificate would need
an external tool; a probabilistic test proves nothing). T105: the long-term P-256 key is held as
octets and digits, range-checked with a mask, and the signer the server calls is the proved one
(T82_digits). P-384 and P-521 are only used to verify public signatures: nothing to move onto
digits.

## Mutation testing (integrate/p3)

91 mutants, each applied alone to a copy of the built tree, then `lake build LeanTLS LeanTLSMath
LeanBrowse` until the first error; the first failing declaration is recorded. All 91 fail to
build. They are the earlier sets ported to the merged code (fix/hardening F1–F38 without F6,
which was dropped before, and F7, whose `Conn.sendRecord` no longer exists and is covered by IO7;
io IO7, IO101–IO110; ct C1–C9 and C4b; spec S1–S14) and 20 new ones for the RFC 9846 items and the private keys:

| mutant | change | first failure |
|---|---|---|
| N1a | T93 client key share from the client random (a value sent in clear, reused) | `clientStart_eq` (IOHandshake.lean) |
| N1b | T93 server key share from the client random instead of a fresh draw | `serverKeys_tls` (IODispatch.lean) |
| N2a | T94 server accepts legacy_version 0x0301/0x0302 (TLS 1.0/1.1) | `checkClientHello_none` (Requirements.lean) |
| N2b | T94 client accepts a ServerHello with legacy_version TLS 1.0/1.1 | `checkHelloCommon_none` (Requirements.lean) |
| N3 | T95 NewSessionTicket not ignored (connection fails) | `T42_cert_request` (Srv.lean) |
| N4a | T96 automatic KeyUpdate one record late (no record to spare) | `T96_key_usage` (Rfc9846.lean) |
| N4b | T96 Dir.seal protects one record more than keyRecordLimit | `seal_dirAt` (IOModel.lean) |
| N5 | T97 one KeyUpdate past the limit | `keyUpdateOp_sends` (IOModel.lean) |
| N6 | T97 update_requested sent again before the peer's KeyUpdate | `keyUpdateOp_sends` (IOModel.lean) |
| N7 | T98 close_notify sent at level fatal | `application_records` (AESGCM.lean) |
| N8 | T98 user_canceled (plaintext) without the following close_notify | `alertRecord_wire` (IOPaths.lean) |
| N9 | T98 received user_canceled treated as an error alert | `T98_closure_alerts` (Rfc9846.lean) |
| N10 | T99 general_error (117) unknown | `T99_error_alerts` (Rfc9846.lean) |
| N11 | T100 ClientHello extension block of 6 bytes accepted | `T100_length_bounds` (Rfc9846.lean) |
| N12 | T102 second HelloRetryRequest answered with illegal_parameter | `clientRetry_keys` (IODispatch.lean) |
| N13 | T102 compression byte not checked | `checkHelloCommon_none` (Requirements.lean) |
| N14 | T104 key check: e·d ≡ 1 mod λ replaced by e·d ≢ 0 mod φ | `consistent_keyOk` (Sign.lean) |
| N15 | T104 CRT dP not checked | `T104_rsa_key` (Rfc9846.lean) |
| N16 | T105 EC key check drops 1 ≤ d < n | `ecKeyOk_eq` (Sign.lean) |
| N17 | T105 GMP Nat on the long-term key digits in the key-digit signer | `p256TailD_eq` (Sign.lean) |

Caveats: C4 (a branch on a secret inside the generic digit code) does not compile, because the
digit code is generic over a word type with no comparison; C4b puts the branch into the word
select itself (`selW`: `if mask == 0 then b else a`, the same value for masks) and fails only
because a proof rewrites with `selW`'s definition, not because a statement becomes false: a
branch inside one machine instruction is outside the operation-trace model (instruction timing is
trusted). F2, F15, C1, C3, C6, N1a and N1b fail by a heartbeat or recursion limit in the first
proof reached, not by a false statement in that proof; each changes a value a later theorem
states (T4, T15, T88, T90, T93), which the build does not reach once the first error stops it.

## History: RFC 8446 coverage (RFC 8446 section numbers)

This is our reading of RFC 8446 against the code. It was made on branch `spec/rfc8446`, carried
into `integrate/hardening` (fix/x509, fix/keys, fix/browse, see the last section) and into
`integrate/p2` (the io, srv, der, aes and der2 streams and T69–T75), then the spec stream
(T76–T85). It is not an independent
formalisation of TLS 1.3. The per-sentence table is [`rfc8446-musts.csv`](rfc8446-musts.csv) and
the theorems are in [`LeanTLS/Requirements.lean`](../LEAN/PROOFS/LeanTLS/Requirements.lean),
[`LeanTLS/Requirements/Srv.lean`](../LEAN/PROOFS/LeanTLS/Requirements/Srv.lean) (T42–T48) and
[`LeanTLS/Requirements/Engine.lean`](../LEAN/PROOFS/LeanTLS/Requirements/Engine.lean) (T69–T75),
[`LeanTLS/Requirements/Prim.lean`](../LEAN/PROOFS/LeanTLS/Requirements/Prim.lean) (T76–T79, T84, T85) and
[`LeanTLSMath/Requirements.lean`](../LEAN/PROOFS/LeanTLSMath/Requirements.lean) (T80–T83, proof-only, with
Mathlib); the index of T1–T85 is [`requirements-index.md`](requirements-index.md).

### How the table was made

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
- **bug_fixed** = `yes` marks rows the code violated and this branch fixes: at `bf4f749` (the
  first commit of the branch has the CSV at that baseline), or at `122bf64`, found by the three
  re-reviews (the notes say "after the re-review").

### Counts (MUST-level sentences, rows 1–318)

| | count |
|---|---|
| total sentences | 318 |
| N/A | 113 |
| applicable | 205 |
| proved | 205 |
| implemented, not proved | 0 |
| not implemented | 0 |
| rows that were violated and are fixed now (`bug_fixed = yes`) | 63 |
| distinct code defects fixed (numbered below) | 36 |
| normative definitions (D1–D5), all proved | 5 |

On `integrate/p2` (the five streams merged, then T69–T75 over the engine model): the counts above
are regenerated from the CSV. Rows 2, 5, 27, 28, 94, 169, 186, 203, 210, 211, 212, 216, 217, 218,
219, 220, 228, 244, 247, 248, 253, 254, 267, 294 and 318 moved from `implemented-not-proved` to
`proved`: the handshake readers of both sides act on the proved CCS, interleaving, alignment and
message decisions and send their alerts (T69, T70), what is sent ends at record boundaries with
the right record versions (T71), a successful server handshake has the proved shape with a fresh
random (T72), the client completes only after authenticating the server (T73; EncryptedExtensions
is only checked, T73_encrypted_extensions), nothing is sent or received after a failure (T74),
and after the handshake plaintext and interleaved records fail the connection (T75). Rows 142,
145 and 146 moved from N/A to `proved` (the client checks the CertificateRequest: T42_flight,
T42_cert_request). Row 19's note now names both suites (T45_suites covers ChaCha20-Poly1305 and
AES-128-GCM). Still `implemented-not-proved`: row 156 (extra certificates in any order: the path
search uses the whole pool, by reading) and row 209 (KeyUpdate before keys of the new generation:
each step of the read loop is proved, `readStep_keys` and T75, but not one statement over a whole
`readOp`). Memory erasure of keys (row 244) is not done; T74 proves they are never used again.

Spec stream (T76–T85): rows 156 and 209 moved from `implemented-not-proved` to `proved`. Row 156:
`chainOk` accepts whenever distinct certificates of the pool, at any positions and among any
others, form a valid path to a trust anchor (`chainOk_complete`, with `chainOk_sound` the converse;
`validate_complete` for the sent list), T84. Row 209: over a whole `readOp` the receiving keys and
secret end as the start's moved forward a whole number of KeyUpdate generations (`readOp_gen`),
`handlePost` moves them once per KeyUpdate message (`handlePost_rd`), and the data branch, the
KeyUpdate answer and failures keep them, T85. Row 244 stays `proved` for what Lean can state (no
operation reads the keys again); erasing the bytes from memory is not a statement Lean can make
about its own runtime (values are immutable and freed by reference counting, not zeroed), and is
trusted. The primitives are now proved against specifications written from their RFCs: T76
(ChaCha20, Poly1305, the AEAD; RFC 8439), T77 (HMAC, HKDF, the key schedule, traffic keys,
Finished; RFC 2104, 5869, 8446 §7, §4.4.4), T78 (X25519; RFC 7748 §5), T79 (P-256 ECDH;
RFC 8446 §7.4.2), T80 (the elliptic-curve group law via Mathlib), T81 (P-521's order is prime by
a kernel-checked ECPP certificate; `n·G = O` on all three curves), T82 (ECDSA signing verifies),
T83 (RSA-PSS signing verifies, for keys whose `p` and `q` are prime).

Mutants for the spec stream (one per specified primitive, each applied alone to the code, then
the module with its theorems built; all killed):

| mutant | change | killed by |
|---|---|---|
| S1 | ChaCha20 quarter round: first rotation 16 → 15 | `qr_eq` (T76) |
| S2 | Poly1305 clamp clears the lowest bit of `r` | `mac_eq` (T76) |
| S3 | AEAD `mac_data`: the two length fields swapped | `macData_eq` (T76) |
| S4 | HMAC `opad` 0x5c → 0x5d | `hmac_eq` (T77) |
| S5 | HKDF-Expand counter starts at 0 | `expand_eq` (T77) |
| S6 | key schedule label `"c hs traffic"` misspelt | `handshakeSecrets_eq` (T77) |
| S7 | X25519 `a24` = 121666 | `rel_step` (`x25519_eq`, T78) |
| S8 | P-256 ECDH returns the y-coordinate | `shared_eval` (`p256Shared_eq`, T79) |
| S9 | ECDSA `s = k⁻¹(e + r·d + 1)`, in the signer and its reference alike (so `ecdsaSign_eq_ref` still holds) | `ecdsaSign_verifies` (T82) |
| S10 | EMSA-PSS separator 0x02 instead of 0x01 | `pssEncode_eq` (T83) |
| S11 | path search fuel one short (a path through every pooled certificate is missed; soundness still holds) | `chainOk_complete` (T84) |
| S12 | the read loop's data branch moves the receiving keys to the next generation | `readLoop_gen` (T85); no earlier theorem fails |

Two further mutants were killed by earlier theorems before the new ones were reached: path
search skipping the last pooled certificate (`dfs_sound`) and `keyUpdateOp` also advancing the
receiving direction (`keyUpdateOp_sends`).

Since the io stream (T28–T34, whole connections in the model of the engine): rows 11, 12, 17,
46, 68, 96, 101, 204, 205, 207, 208, 225, 243, 245, 249, 251, 255, 295 and 300 became `proved`;
rows 226 and 246 stay `proved` and now cite T34/T33 (226 covers every send path, including a second
ClientHello with a large cookie, which is now fragmented); rows 169, 203, 211 and 212 went back to
`implemented-not-proved` (the decision is proved; that the engine's handshake readers dispatch it
is code, not a theorem). Rows 55 and 83 are left to the srv and der streams.

Since the re-reviews (at `122bf64`): rows 9, 34, 41, 42, 48, 118 and 137 became `proved` (the
server now sends a HelloRetryRequest and skips early data; rows 41, 42, 48, 118 and 137 were N/A
because of that), and row 268 became `not-implemented` (signature_algorithms_cert).

On `proof/srv` (T42–T48): rows 80, 149, 150, 151, 166, 167, 168 and 268 moved from
`not-implemented` to `proved` (defects 37–40 below), and rows 19, 23, 58, 65, 153, 161, 162, 213,
221, 222, 223, 229, 269, 279, 280, 283, 284, 285, 302, 308 and 311 from `implemented-not-proved` to
`proved`. Rows 217, 218, 225, 295 and 300 stay `implemented-not-proved`: they are about the record
reader and handshake buffering, which are IO (the io stream's work). Row 156 stays too: the
end-entity-first part is proved (`T47_certificates_sni`), tolerance of extra certificates and any
order is by reading. Rows 142, 145 and 146 (CertificateRequest after EncryptedExtensions, its
signature_algorithms, unrecognized extensions) stayed N/A on that branch; `integrate/p2` marks
them `proved` (`T42_flight`, `T42_cert_request`).

The der2 stream (proof/der2) moved no row (the certificate rows were already `proved`) but
removed assumptions behind them: T62–T64 prove SHA-2, RSA (PKCS#1 v1.5, PSS) and ECDSA
(P-256, P-384, P-521) verification against FIPS 180-4, RFC 8017 and SEC 1, T68 that every
certificate signature path building accepts is one of those, and T66 the RFC 5280 §7.1 name
comparison (a documented strict subset) and name constraints on intermediates; T65 the strict
PEM/base64 reader and T67 the private-key parsers. Rows 73, 107, 155, 159, 174, 180 and 266
cite them.

Every proof in `Requirements.lean` is kernel-checked. There is no `sorry`, no `native_decide` and
no new axiom (`#print axioms` on every T-theorem lists only `propext`, `Quot.sound` and `Classical.choice`).

### Code defects found and fixed (RFC section)

Numbered so the count can be checked. 1–23 were fixed before the re-reviews, 24–36 after.

Client:
1. `legacy_session_id_echo` was not checked (§4.1.3).
2. There was no downgrade-sentinel check (§4.1.3).
3. HelloRetryRequest: version, session id, cipher suite and compression were not checked (§4.1.4).
4. HelloRetryRequest: the group was not required to be ours and different from the one sent (§4.2.8).
5. An HelloRetryRequest that leaves the ClientHello unchanged was not refused (§4.1.4).
6. The suite and group were not required to stay the same in the ServerHello (§4.1.4).
7. A cookie-only HelloRetryRequest made the client create a new share or fail (§4.1.2).
8. Unsolicited or forbidden extensions in ServerHello, HelloRetryRequest and EncryptedExtensions
   were accepted, and so were duplicate extensions (§4.2, §4.3.1).
9. The encrypted server flight was accepted in any order, and EncryptedExtensions could be skipped
   (§4, Appendix A).
10. An empty or malformed Certificate silently became an empty list (§4.4.2.4), and a non-empty
    certificate_request_context was accepted (§4.4.2).
11. Handshake bytes after ServerHello or after the server Finished, in the same record, were taken
    as the next message (§5.1).

Both sides:
12. Plaintext records of up to 2^14+256 bytes were accepted (§5.1), and inner plaintext over
    2^14+1 bytes was not refused (§5.4).
13. change_cipher_spec content was not checked, and CCS was accepted after the handshake (§5).
14. Empty handshake and alert fragments were accepted (§5.1, §5.4).
15. A KeyUpdate with request_update ≥ 2 was accepted, and data after a KeyUpdate in its record was
    accepted (§4.6.3, §5.1).
16. Sequence-number wrap was not guarded (§5.3).
17. After a fatal error the connection could still send and read (§6).
18. EOF without close_notify was reported as a clean end of data (§6.1). Now `Conn.read` returns
    `none` **only** after a real close_notify. Every other end throws: EOF (`truncationError`), bad
    record MAC, any other alert, a decode error. The server's `read` follows the same rule; both
    dispatch on the pure `readOutcome` (`T9_read_outcome`).

Server:
19. The compression methods were ignored (§4.1.2), and `legacy_version` 0x0300 was accepted (D.5).
20. A missing signature_algorithms, a missing supported_groups or key_share, or one without the
    other, was not refused with missing_extension (§4.2.3, §9.2).
21. pre_shared_key without psk_key_exchange_modes was not refused (§4.2.9).
22. A share for a group not in supported_groups could be answered (§4.2.8).
23. Data after the ClientHello or the client Finished in the same record was accepted (§5.1).

Found by the re-reviews of `122bf64`:
24. Server: no HelloRetryRequest when supported_groups overlaps but key_share does not (§4.1.1,
    row 9). Now `T23d_hrr`, `T23e_second_hello`; tested with `openssl s_client -groups P-384:P-256`.
25. Server: with no group overlap and an ALPN mismatch it answered no_application_protocol, not
    handshake_failure (§4.1.1, row 7). The group check now comes first (`T23c_no_group`).
26. Client: it sent no alerts, although row 201 requires unexpected_message (§4.6.2, §6.2). It now
    sends the decided alert, plaintext before handshake keys, sealed afterwards (`T27_alerts`,
    `T7_alert_sealed`).
27. Server: it sent plaintext alerts after the ServerHello and none after the handshake (§5, §6).
    Alerts are now sealed under the current key (`alertRecord`).
28. Parsers ignored trailing bytes after a message or extension body (§6 decode_error).
    `Parser.run` and `Parser.sub` now require exact consumption (`run_ok`).
29. Server: a legacy_session_id longer than 32 bytes was accepted and echoed (§4.1.2).
30. Extension lists were cut silently after 64 or 128 entries, so a duplicate beyond the cut was
    not seen (§4.2, row 55). Lists are now read to their full byte length.
31. A CCS or alert between fragments of a handshake message was accepted, and after the handshake
    a close_notify in the middle of a message ended the stream (§5.1, rows 216–217).
    `T8_hs_ccs`, `T9_no_interleave`.
32. Server: pre_shared_key not last was not refused with illegal_parameter (§4.2.11, row 137).
33. Client: extensions in a CertificateEntry, which it never asks for, were ignored, not refused
    with unsupported_extension (§4.4.2, §4.2). `T18_entry_extension`.
34. Server: offered early data was answered with bad_record_mac instead of being skipped
    (§4.2.10, row 118). `T23f_skip_early`.
35. Client: server_name was sent for IP literals (RFC 6066 §3, which §9.2 requires).
    `T22_no_sni_for_ip`.
36. Client: RSASSA-PSS certificate signatures (rsa_pss_rsae_sha256 "for certificates", §9.1,
    row 266) were not supported. `X509.verifyWith` now verifies them with RFC 4055 parameters.
37. Client: a CertificateRequest aborted the handshake; it now answers with an empty Certificate
    (the request's context) and Finished (§4.4.2, rows 149–151, 285). `T42_flight`, `T42_final`,
    `T42_cert_request`.
38. Server: its own chain's signature algorithms and keyUsage were not checked; `acceptWith` now
    chooses among the identities for the name by key scheme, digitalSignature, advertised chain
    algorithms and the SHA-1 rules, else handshake_failure (§4.2.3, §4.4.2.2, rows 80, 166–168).
    `T43_server_identity`, `T43_refuse`.
39. signature_algorithms_cert was neither sent nor read (§9.2, row 268). `T44_sig_algs_cert`.
40. Server: after a HelloRetryRequest the identity was chosen from the first ClientHello's
    server_name but the second's was reported; the second ClientHello must now keep server_name,
    signature_algorithms and signature_algorithms_cert, else illegal_parameter (§4.1.2).
    `T48_compat`.

### The most important things not proved or not implemented

Not implemented:
- Client certificates: the client has none, so it always answers a CertificateRequest with an
  empty Certificate; the server never requests one. The server does not send cookie (its
  HelloRetryRequest is stateful).
- The server's chain choice reads each certificate's signature algorithm from `X509.parse`
  (trusted parser) and matches ECDSA by hash only, as OpenSSL does (the curve is not compared).

Implemented but not proved:
- **The IO shell.** The connection logic is one program per operation (`clientConnect`,
  `serverAccept`, `writeOp`, `readOp`, `keyUpdateOp`, `closeOp`) over an effect interface
  (`Prog`, Client.lean); `connect`, `accept` and every `Conn` operation run it through the one
  interpreter `Prog.interp` with socket effects, and the model `Model.run` is that interpreter
  with pure effects (`run_eq_interp`, T28). T28–T34 prove, for every input stream, random tape and
  clock: the client's first flight and its second ClientHello (T29), fresh disjoint random draws
  (T30), sequence numbers and keys over whole connections, the Finished under the handshake key
  and application keys only after it (T31, kills mutant M7), KeyUpdate (T32), alerts, close,
  silence after failure, end-of-data only after close_notify, handshake and read deadlines (T33),
  and that every record sent on every path is well-formed (T34). T69–T75 add that the handshake
  readers act on the proved decisions and the server's and client's handshake shape; T85 states
  row 209 over a whole read. Trusted: the socket and
  transport effects deliver and send the bytes given, in order; the clock; `IO.Ref` used by one
  task; `IO.getRandomBytes` returns uniformly random bytes.
- **The parsers** (`parseServerHello`, `parseClientHello`, `parseCertificateCtx`, `X509.parse`,
  PEM/base64, `timeOf`) are not specified as a whole: every protocol theorem is about the parsed
  value. Facts proved about them: `run_ok` (exact consumption), `parseServerHello_isHRR`,
  `parseCertificateCtx_ctx`, `parseExts_unknownCritical`, `bcCA_iff`.
- **The cryptographic primitives** are now proved against specifications written from their
  standards: AES-128 and GCM (T49, T50), SHA-2 and signature verification (T62–T64, T68),
  ChaCha20-Poly1305 (T76), HMAC/HKDF and the key schedule (T77), X25519 (T78), P-256 ECDH (T79),
  ECDSA and RSA-PSS signing (T82, T83). Still assumed: that RSA keys' `p` and `q` are prime (the
  key loader checks the other relations and a test signature, not primality). The protocol
  theorems treat the primitives as given functions.
- **KeyUpdate** is tested live against `openssl s_client` (`sc_keyupdate`: three KeyUpdates, echo intact).

### Gaps owned by the other branches, after the merge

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
  one trailing dot dropped). Names with an empty label after `*` are now rejected. IP hosts are
  matched only against iPAddress entries, byte for byte (`nameOk_ip`, `nameOk_dns`; before the
  re-review they were compared like DNS names).
- **Certificate chain validation:** proved for all inputs: `X509.validate_sound` (an accepted
  chain is a `ValidPath`: leaf first, validity, no unknown critical extension, serverAuth,
  digitalSignature if keyUsage is present, host name, each certificate signed by the next one's key, issuers are CAs with keyCertSign and enough
  pathLen, top certificate is or is signed by a trusted root). With T15 this means the client
  connects (unless `insecure`) only to a server whose chain is a `ValidPath`. Still not proved: signature verification
  itself (a black box in `validate_sound`; `Spec/KeysProps.lean` proves that accepted ECDSA,
  PKCS#1 v1.5 and RSA-PSS signatures pass the checks of SEC1 §4.1.4 and RFC 8017, not that the
  curve and modular arithmetic are the group laws) and revocation (not implemented). Since the
  der stream: name constraints (dNSName, iPAddress; critical or not) are enforced for every CA
  in the path including the trust anchor, a trust anchor that signs a certificate must itself be
  a valid CA, an intermediate with extendedKeyUsage must allow serverAuth (`X509.validate_cas`,
  T40), and RSA keys are bounded (T40b).
- **Looping CA chain (DoS):** fixed and proved: `X509.validate_sigChecks` bounds path building
  to `9 · (8 + R)` signature checks for `R` roots, whatever the server sends. Tested: eight
  mutually issuing CA certificates are rejected quickly (`Spec/X509.lean`).
- **LeanBrowse truncated bodies:** fixed and proved on the browser side, relying on the read
  contract above (T9): `parseResponse_content_length`, `parseResponse_chunked`,
  `Chunked.decodeRest_truncated` (a short or unterminated body is an "incomplete page"),
  `finishRead_broken` (a broken read is never a page), and the close_notify rule of the read loop:
  `framing_complete_shown`, `readLoopStep_broken_incomplete`, `closeDelimited_not_complete`, and
  `readLoopStep_failed_complete` (a failed read after a complete message, even with stray bytes
  after it, ends the page as complete). `tlsReadResponse` maps every read result through the pure
  `readResultOf` (`readResultOf_error`: a TLS error is never a clean close).
  Not proved: that `tlsReadResponse`/`recvAll` (IO) run `readLoopStep` as written.
- **Terminal escape codes from page content:** fixed and proved: `Html.render_no_control`,
  `Term.Doc.plain_ok`, `Term.Doc.ansi_ok`, `Term.seg_no_newline`, `screen_safe`, `dump_safe`. Not
  proved: that the IO prints only through `Term.emit`/`Term.emitErr` (checked by reading
  `LBrowse.lean`).
- **Behaviour for servers that close TCP without close_notify** (www.google.com does): `lbrowse`
  shows the page when its HTTP framing (Content-Length, or the chunked last chunk and trailer
  section) says it is complete, because it stops reading at that point, or when a read fails
  after such a message (stray bytes after it included); an EOF before that point,
  or for a close-delimited body, is a truncation ("incomplete page"). This is the application's
  decision that RFC 8446 §6.1 and RFC 9112 §9.8 leave open. `tlsget`, which does not parse HTTP,
  prints what arrived and exits with code 3 ("may be complete or truncated").
- **Rows with new supporting theorems outside `Requirements.lean`** (status not changed):
  row 107 (§4.2.8.2, P-256 public values on the curve): ECDH decodes the peer's share with
  `EC.Curve.decodePoint`, and `decodePoint_sound` proves it returns only affine points on the
  curve; rows 70 and 266 (key type and signature support): `identity_ofPem_matches`,
  `Sign.certVerify_verifies` and the verification soundness theorems in `Spec/KeysProps.lean`
  (`verifyPssSalt_sound` for PSS with any salt length; certificates now require salt length =
  hash length, `X509.decPss_salt`);
  row 155 (leaf first): `validate_sound` takes the first certificate sent as the leaf. (Rows 70,
  73, 74, 107, 155, 159, 164, 174, 256 and 266 are now `proved` by T35–T41, T53 and T54; see the
  counts section.)
