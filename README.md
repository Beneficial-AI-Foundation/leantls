# LeanTLS + LeanBrowse

A TLS 1.3 client and server library written from scratch in Lean 4 (`LeanTLS`) and a small
terminal web browser built on it (`LeanBrowse`). The server side powers HTTPS in
[leannginx](https://github.com/Beneficial-AI-Foundation/leannginx). Both compile to native code through C. Tests are written as
**specs**: Lean theorems that `lake build` checks. There is no separate runtime test suite.

> ⚠ **Research code, not production TLS.** It validates certificate chains against your system's
> root certificates, checks the hostname and the server's CertificateVerify signature. It does not
> check revocation and nobody has audited it. The secret-key operations of ECDH (X25519, P-256),
> P-256 key generation and ECDSA P-256 signing run on fixed-width 32-bit digits with masks instead
> of branches (`LeanTLS/CT`), proved equal to the reference code, with an operation list proved
> the same for every secret (T86–T92); the server's long-term P-256 key is held as its octets and
> digits, never as a `Nat` (T105). RSA private-key operations still use GMP-backed `Nat`
> arithmetic (blinded, fixed schedule), which is **not constant-time**. Lean cannot state time:
> what is proved is a statement in an operation-trace model (`LeanTLS/Leak.lean`), and the
> compilers and the CPU are trusted (see [Security notes](#security-notes)).

- [Install](#install)
- [Use the browser: `lbrowse`](#use-the-browser-lbrowse)
- [Use the HTTPS fetcher: `tlsget`](#use-the-https-fetcher-tlsget)
- [Use LeanTLS as a library](#use-leantls-as-a-library)
- [Use LeanTLS as a server](#use-leantls-as-a-server)
- [What's implemented](#whats-implemented)
- [What's proved](#whats-proved)
- [Security notes](#security-notes)
- [Not done yet](#not-done-yet)

## Install

### From source (macOS or Linux)

You need [elan](https://github.com/leanprover/elan), the Lean toolchain manager. The repository
pins Lean 4.36.0, and elan installs it on the first build. You also need a C toolchain, which
ships with Lean.

```sh
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh     # if you don't have elan yet
git clone https://github.com/Beneficial-AI-Foundation/leantls
cd leantls
lake build                     # checks every proof and spec (a few minutes)
lake build tlsget lbrowse      # builds the two binaries
mkdir -p ~/.local/bin && cp .lake/build/bin/lbrowse .lake/build/bin/tlsget ~/.local/bin/   # ~/.local/bin must be on PATH
```

The first `lake build` fails if any proof or spec fails, so a successful build means every theorem in
[What's proved](#whats-proved) was checked on your machine.

### Root certificates

LeanTLS reads trusted roots from `$SSL_CERT_FILE` if it is set. Otherwise it uses the first system
bundle it finds: `/etc/ssl/cert.pem` (macOS), `/etc/ssl/certs/ca-certificates.crt` (Debian,
Ubuntu) or `/etc/pki/tls/certs/ca-bundle.crt` (Fedora, RHEL).

## Use the browser: `lbrowse`

```sh
lbrowse                                   # opens https://example.com
lbrowse https://en.wikipedia.org/wiki/Lean_(proof_assistant)
lbrowse news.ycombinator.com              # https:// is assumed
lbrowse --dump https://lean-lang.org      # print the page and its links, then exit
lbrowse --insecure https://localhost:8443 # skip certificate checks (testing only)
```

Every page starts with a status line. It shows 🔒 and the chain length when the certificate was
verified, and a warning for `--insecure` or plain `http://`. Links appear inline as `[n]`.

| Key | Action |
|---|---|
| Enter | next page of text (40 lines) |
| `<n>` | follow link number `n` |
| `g <url>` | go to a URL |
| `b` | back |
| `l` | list all links with their URLs |
| `r` | reload |
| `t` | back to the top of the page |
| `h` or `?` | help |
| `q` | quit |

Pages are fetched with HTTP/1.1 and redirects are followed (at most 8; never from https to
http). HTML is rendered as text: headings, paragraphs, lists, preformatted blocks and image alt
text. Scripts, styles and CSS are ignored. Set `COLUMNS` to change the wrap width. Control
characters from the server (ESC, BEL, CSI, ...) are shown as visible stand-ins, never sent to the
terminal.

**Complete or truncated?** Many servers (Google, for example) close TCP without TLS close_notify
right after a complete response. lbrowse decides by the HTTP framing (RFC 9112 §6.3, §9.8): it
stops reading as soon as the `Content-Length` bytes, or the chunked last chunk and trailer
section, have arrived, and shows the page; how the connection ends afterwards does not matter. If
the connection breaks before that point, or a body without length or chunking (close-delimited)
ends without close_notify, lbrowse reports "incomplete page" and shows nothing (exit code 1 with
`--dump`). The rule is proved (see [What's proved](#whats-proved)).

## Use the HTTPS fetcher: `tlsget`

```sh
tlsget example.com                        # GET / and print the raw HTTP response
tlsget github.com /about                  # another path
tlsget localhost / 8443                   # another port
tlsget --insecure localhost / 8443        # skip certificate checks
```

The connection summary goes to stderr, for example
`TLS 1.3 with github.com: ChaCha20-Poly1305, X25519; certificate verified (3 in chain)`. The
response goes to stdout: raw bytes when piped, with control characters shown as visible stand-ins
on a terminal. `tlsget` does not parse HTTP, so only TLS close_notify tells it the response is
complete.

| Exit code | Meaning |
|---|---|
| 0 | the server ended with close_notify; everything it sent was printed |
| 1 | error: connection, handshake or certificate failure, or a TLS error (bad record MAC, alert, ...) after the bytes printed |
| 2 | usage error, invalid host name or port |
| 3 | the server closed TCP without close_notify (RFC 9846 §6.1). The bytes printed may be the whole response or a truncated one; tlsget cannot tell. `www.google.com` ends this way. Use `lbrowse`, which decides by HTTP framing |

## Use LeanTLS as a library

Add the dependency to your `lakefile.toml`:

```toml
[[require]]
name = "leantls"
git = "https://github.com/Beneficial-AI-Foundation/leantls"
rev = "main"
```

Then:

```lean
import LeanTLS.Client

def main : IO Unit := do
  let trust ← LeanTLS.TrustStore.load            -- load the system roots once, reuse them
  let c ← LeanTLS.connect "example.com" 443 (some trust)
  IO.println s!"verified: {c.verified}, group: {c.group}, chain: {c.peerCerts.length}"
  c.writeString "GET / HTTP/1.1\r\nHost: example.com\r\nConnection: close\r\n\r\n"
  let response ← c.readAll                        -- or `c.read` for one chunk at a time
  c.close
  IO.println (String.fromUTF8! response)
```

`connect` throws an `IO.userError` with the reason if the handshake fails, the chain does not lead
to a trusted root, the certificate is expired or doesn't name the host, or the CertificateVerify
signature is invalid. `c.read` returns `none` only after the server's close_notify; a connection
closed without one throws `LeanTLS.truncationError` (RFC 9846 §6.1), and every other failure
throws too (`Requirements.T9_read_contract`). `connect` takes `timeoutMs` (each read, default
30000) and `handshakeMs` (the whole handshake, default 30000): past the deadline the handshake
fails with "handshake timed out" and `c.read` throws "read timed out" (`Requirements.T33_deadline`). Whether data that ended without close_notify is
complete is the application's decision (lbrowse uses HTTP framing). The pure building blocks can also be used on their own: `SHA256.hash`,
`SHA512.hash384`, `hmac`, `HKDF`, `AEAD.sealMsg`/`openMsg`, `X25519.x25519`, `RSA.verifyPss`,
`EC.verifyDer`, `X509.parse` and `X509.validate`.

## Use LeanTLS as a server

`LeanTLS.Server.accept` runs the server handshake over any byte stream (a `Transport` with
`recv`/`send`), so the caller keeps control of sockets and timeouts:

```lean
import LeanTLS.Server
open LeanTLS Server

-- once, at startup
let ident ← IO.ofExcept (Identity.ofPem (← IO.FS.readFile "cert.pem") (← IO.FS.readFile "key.pem"))
-- per connection, inside `Async`
let t : Transport := { recv := myRecvWithTimeout, send := sock.send }
match ← accept t (fun _sni => some ident) 60000 with
| .tls c => do
  let req ← c.read 60000          -- `none` = timeout, `some none` = closed
  c.write "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nhi".toUTF8
  c.close
| .plain bytes => ...             -- the peer sent something that is not TLS (e.g. plain HTTP)
| .failed reason => ...
```

Certificates: ECDSA P-256 keys (signed with `ecdsa_secp256r1_sha256`, deterministic RFC 6979
nonces) or RSA keys (`rsa_pss_rsae_sha256`), from PEM (`PRIVATE KEY`, `EC PRIVATE KEY`,
`RSA PRIVATE KEY`; not encrypted). `Identity.ofPem` checks that the key is a consistent key pair
(RSA: `n = p·q`, `e·d ≡ 1 mod lcm(p−1, q−1)`; P-256: public point `= d·G`), that its public half
is the leaf certificate's key, and that a test signature passes LeanTLS's own verifier. Every
CertificateVerify is checked with LeanTLS's own verifier before it is sent. The callback receives
the SNI name, so different names can get different certificates. The server's `Conn.read` follows
the client's close_notify rule: `some none` only after close_notify.

## What's implemented

| Layer | Module | Notes |
|---|---|---|
| SHA-256, HMAC, HKDF | `LeanTLS/SHA256.lean`, `HKDF.lean` | FIPS 180-4, RFC 2104, RFC 5869 |
| SHA-384, SHA-512 | `SHA512.lean` | FIPS 180-4 |
| ChaCha20, Poly1305, AEAD | `ChaCha20.lean`, `Poly1305.lean`, `AEAD.lean` | RFC 8439; Poly1305 runs a 26-bit-limb version proved equal to the spec (`macFast_eq`, compiled in via `@[csimp]`); `AEAD` runs AES-128-GCM for 16-byte keys, ChaCha20-Poly1305 otherwise |
| AES-128, GCM | `AES.lean`, `GCM.lean` | FIPS 197 (S-box as the affine map of the GF(2^8) inverse; compiled as a Boolean circuit proved equal at every byte) and SP 800-38D (GHASH by Algorithm 1; compiled as a masked 64-bit-word version proved equal) |
| Operation traces | `Leak.lean` | the model behind the constant-trace theorems (T59–T61, T86–T92) |
| Fixed-width secret arithmetic | `CT/Machine.lean`, `Digits.lean`, `Field.lean`, `Ladder.lean`, `Curve.lean`, `P256.lean` | code generic over an abstract 32-bit word whose only operations each record one event; Montgomery fields; masked X25519 ladder; Jacobian P-256 double/add with every exceptional case selected by masks; proved equal to the `Nat` reference code (T86–T92) |
| X25519 | `X25519.lean` | RFC 7748; runs the masked ladder on digits (`CT/Ladder.lean`), proved equal to the `Nat` ladder (`x25519_eq_nat`) |
| P-256 / P-384 | `EC.lean` | ECDSA verification (`Nat`, public data); the `Nat` reference for P-256 ECDH, key generation and `smulFixed`; the binaries run the digit versions in `CT/P256.lean` |
| RSA verification | `RSA.lean` | PKCS#1 v1.5 and PSS (RFC 8017) |
| DER / ASN.1 | `ASN1.lean` | offset-based, total, bounds proved |
| X.509 path validation | `X509.lean` | chain to system roots; validity dates; issuers must be CAs with keyCertSign (where keyUsage is present) and respect pathLenConstraint (RFC 5280 §4.2.1.9); unknown critical extensions rejected; hostname (RFC 6125) and IP address (iPAddress entries only); leaf keyUsage must allow digitalSignature; RSASSA-PSS certificate signatures (RFC 4055); at most 8 extra certificates and `9·(8+R)` signature checks per chain; CertificateVerify |
| Record layer, handshake framing | `Record.lean` | RFC 9846 §5, §4 |
| Key schedule | `KeySchedule.lean` | RFC 9846 §7 |
| Handshake messages | `Messages.lean`, `IP.lean` | ClientHello (no SNI for IP literals), ServerHello, HelloRetryRequest, Certificate, CertificateVerify; parsers refuse trailing bytes |
| Client (pure core + IO) | `Client.lean` | pure decision functions (`helloStep`, `flightStep`, `readStep`, `postHandshake`, `Dir.seal`/`Dir.open`); `Std.Async` TCP/DNS, trust store, KeyUpdate, close_notify |
| Signing, private keys | `Sign.lean` | ECDSA P-256 with RFC 6979 nonces (blinded inversion), RSA-PSS (base blinding), key-pair checks on load, verify-after-sign, PKCS#8 / SEC1 / PKCS#1 PEM |
| Server handshake (pure) | `ServerMessages.lean` | ClientHello parsing, negotiation (accept, HelloRetryRequest or alert), ServerHello … Finished |
| Server connection (IO) | `Server.lean` | `Std.Async`, caller-supplied transport, SNI, HelloRetryRequest, early data skipped, sealed alerts, KeyUpdate, close_notify |
| RFC 9846 requirements | `Requirements.lean`, `Requirements/Srv.lean`, `Requirements/Engine.lean`, `Requirements/Rfc9846.lean` | T1–T75, T93–T105 (index in [`docs/requirements-index.md`](docs/requirements-index.md)): MUST-level sentences as theorems about the functions above and about whole connections in the engine model |
| Specs | `LeanTLS/Spec/*.lean` | known-answer vectors (`Kernel`, `Native`, `RFC8448`, `Signatures`, `X509`, `Server`) and general properties (`X509Props`, `KeysProps`) |
| URL parsing and resolution | `LeanBrowse/Url.lean` | RFC 3986 §5.2 |
| Chunked transfer coding | `Chunked.lean` | RFC 9112 §7.1 |
| HTTP/1.1 client | `Http.lean` | https over LeanTLS, plain http over TCP, Content-Length/chunked framing, read loop (`readLoopStep`), redirects |
| HTML → text | `Html.lean` | total tokenizer (no `partial`) and renderer, numbered links |
| Terminal output | `Term.lean`, `Screen.lean` | sanitized `Doc` segments, plain and SGR-colour output |
| Browser specs | `LeanBrowse/Spec/Examples.lean` | concrete cases (`native_decide`) |

`LeanBrowse` uses only LeanTLS's public API. The two are separate libraries in one Lake package, so
tools that analyse the root package, such as VeriLib, see both.

Cipher suites: `TLS_CHACHA20_POLY1305_SHA256` and `TLS_AES_128_GCM_SHA256`. The client offers
both, ChaCha20-Poly1305 first (`connect (suites := [TLS13.TLS_AES_128_GCM_SHA256])` offers only
AES-128-GCM); the server picks ChaCha20-Poly1305 when the client offers it, otherwise
AES-128-GCM. ChaCha20-Poly1305 is preferred because it is much faster here (about 30 MB/s against
about 1.5 MB/s, see [Not done yet](#not-done-yet)). Key exchange is X25519, or P-256 after a
HelloRetryRequest. Accepted server signatures:
- **CertificateVerify:** ECDSA P-256/P-384 and RSA-PSS.
- **Certificates:** the same, plus RSA PKCS#1 v1.5 and RSASSA-PSS with RFC 4055 parameters
  (SHA-256/384/512, MGF1 with the same hash, salt length = hash length; RSA keys with the
  rsaEncryption OID only, so no rsa_pss_pss). No MD5 or SHA-1. Certificate keys: RSA of 1024–8192
  bits, P-256 and P-384.

Tested against Cloudflare, Google, GitHub, Wikipedia, Hacker News, example.com and lean-lang.org
(certificate chains validated against the system roots; lbrowse shows each page complete, including
Google's, which closes without close_notify). Also tested against `openssl s_server`, with HelloRetryRequest, RSA-PSS, a wrong hostname,
an expired certificate and an untrusted root (each accepted or rejected as it should be). The test
logs are not in the repository.

The server accepts TLS 1.3 only (a TLS 1.2 client gets `protocol_version`), with ChaCha20-Poly1305
and an X25519 or P-256 key share. A client that lists X25519 or P-256 in supported_groups but sent
no usable share gets a HelloRetryRequest for that group (stateful, no cookie). Offered early data
is skipped (up to 64 KiB), never accepted. Tested with curl, OpenSSL `s_client` (X25519, P-256,
`-groups P-384:P-256` through a HelloRetryRequest, ECDSA and RSA certificates), Python's `ssl` and
Go's `crypto/tls`.

## What's proved

Every statement below is a Lean theorem that `lake build` checks. "For all inputs" means the
theorem quantifies over every key, message, byte string, certificate or URL. Unless marked
`native_decide`, the theorems rely only on Lean's standard axioms (`propext`, `Classical.choice`,
`Quot.sound`). What is *not* proved is listed at the end of this section; read it too.

### Primitives and framing (for all inputs)

- `AEAD.openMsg_sealMsg`: decrypting a sealed message returns the original.
  `AEAD.openMsg_some_tag`: `openMsg` accepts only when the tag matches.
- `ChaCha20.encrypt_encrypt`: decryption inverts encryption.
- `Poly1305.macFast_eq`: the fast 26-bit-limb Poly1305 equals the arbitrary-precision specification
  for every key and message (about 50x faster; the compiler uses it in place of the spec).
- `Record.openRecord_sealRecord`: a protected TLS record opens to the exact content and type.
- `Record.parseInner_inner`: inner-plaintext decoding round-trips for any zero-padding length.
- `Record.parseHs_hsMsg`: handshake framing round-trips and leaves trailing bytes untouched.
- `ASN1.tlv_bounds`: every DER element the parser returns lies inside the buffer, after its header.
- `X25519.clamp_mul8`, `clamp_range`: scalar clamping facts. `Spec.KeysProps.ladderXZ_eq_ref`:
  the X25519 ladder (RFC 7748, arithmetic conditional swaps) returns the same projective `(X, Z)`
  as the textbook Montgomery ladder that branches on each scalar bit, with the textbook x-only
  doubling and differential-addition formulas. `X25519.ladderXZ_trace`: the ladder's operation
  trace is 255 ladder steps for every scalar and u-coordinate (model: `LeanTLS/Leak.lean`). (`ladder_lt` is a range fact only: it holds for any function
  that ends in `% p`.)
- Output sizes: `hash_size`, `hmac_size`, `expand_size`, `expandLabel_size`, `trafficKeys_sizes`,
  `pad_size_mod`.

### RFC 9846 requirements (`LeanTLS/Requirements.lean`, `Requirements/Srv.lean`, `Requirements/Engine.lean`, `Requirements/Rfc9846.lean`, for all inputs)

The MUST-level sentences of RFC 9846 that apply to LeanTLS are stated as theorems about the
functions the client and server connection code calls, and (T28–T34, T69–T75) about whole
connections run by the engine; T76–T83 prove the cryptographic primitives against their RFCs.
The index of T1–T105 (file and topic of each) is
[`docs/requirements-index.md`](docs/requirements-index.md). Each theorem's docstring quotes
the RFC sentence; section numbers are RFC 9846's (RFC 9846 obsoletes RFC 8446 and renumbers
§4: 8446's §4.1.x is 9846's §4.2.x, …, §4.6.x is §4.7.x; Appendices D, E are E, F). The
per-sentence table is [`docs/rfc9846-musts.csv`](docs/rfc9846-musts.csv), made from the RFC 9846
text; counts, the sentences new or changed since RFC 8446, and gaps are in
[`docs/rfc9846-coverage.md`](docs/rfc9846-coverage.md) (the RFC 8446 table
[`docs/rfc8446-musts.csv`](docs/rfc8446-musts.csv) is kept as history). Of the 331 MUST-level
sentences of RFC 9846, 111 do not apply (features LeanTLS does not have); of the 220 that apply,
219 are proved and one is implemented but not proved (row 57, extension bodies with data left
over: proved for the server's ClientHello reader, by reading for the client's ServerHello and
EncryptedExtensions). None is missing. The 18 new and 7 changed sentences are covered by T93–T103
(key shares never reused, only TLS 1.3 with legacy_version 0x0303, NewSessionTicket ignored, the
§5.5 key usage limits with an automatic KeyUpdate, the KeyUpdate limits, close_notify at level
warning, user_canceled followed by close_notify and ignored on receipt, general_error, the
corrected length bounds, a second HelloRetryRequest answered with unexpected_message).

- **Record layer:** the nonce is `iv XOR seq` (T1). Each direction has its own sequence number,
  which starts at 0, increases by one per record and refuses to wrap, so no nonce repeats (T2).
  A key protects at most `keyRecordLimit` = 2^24 records (RFC 9846 §5.5: 2^24.5 full-size records
  for AES-GCM; `Dir.seal` refuses the next one), and a write that would reach the limit first
  sends a KeyUpdate and continues under the next key, so no key encrypts more than the limit
  (T96). A KeyUpdate asks for the peer's update only once until the peer's KeyUpdate arrives, at
  most 2^48 − 4 KeyUpdates are sent (§4.7.3, T97).
  Every write goes through `Dir.sealAll` (`sealAll_spec`), and any sequence of writes on a
  connection, each keeping the direction the previous one returned, uses strictly increasing
  sequence numbers with at most 2^14 bytes per record (`T2_writes`, `T7_sent_length`). Length
  limits give record_overflow (T3). Plaintext is released only if the tag (Poly1305, or GCM's
  GHASH-based tag) equals the recomputed one, byte for byte (T4). Inner-plaintext,
  change_cipher_spec and empty-fragment rules hold (T5–T8). All of these are stated for every
  key, so for both suites.
- **TLS_AES_128_GCM_SHA256 (§9.1):** AES-128 follows FIPS 197 (the S-box is the affine map of the
  GF(2^8) inverse, `ginv_mul`), and the FIPS 197 vectors hold (T49). With a 16-byte key the
  record AEAD is GCM-AE/GCM-AD of SP 800-38D; opening what was sealed returns it, and for a given
  ciphertext and header exactly one tag is accepted (T50). The client offers only the two suites
  and accepts only an offered one; the server picks ChaCha20-Poly1305 when offered, else
  AES-128-GCM, ignores suites it does not implement and keeps its choice across a
  HelloRetryRequest (T51). Keys are 16 bytes for AES-128-GCM and 32 for ChaCha20-Poly1305 and
  KeyUpdate keeps the length (T52). Known answers: McGrew–Viega test cases 1–6 (kernel) and the
  RFC 8448 §3 records, byte for byte (`Spec/AESGCM.lean`).
- **Closure:** both `read`s dispatch on the pure `readOutcome`: end-of-data only after an
  authenticated close_notify, EOF without close_notify is a distinct truncation error, and while a
  handshake message is partly received no other record type is accepted (T9, §5.1, §6.1).
- **Alerts:** the pure steps decide which alert each error gets (`helloStep`, `flightStep`,
  `checkHsCCS`, `readOutcome_alert`: an alert only for an error this side detected). Both sides
  send it, best effort: plaintext before keys (the server: before it sent its ServerHello),
  sealed under the current key afterwards (`T7_alert_sealed`, `T27_alerts`). The handshake
  readers send it: every record or message a decision refuses ends the handshake with that
  decision's alert (T69, T70).
- **Client handshake:** a ServerHello or HelloRetryRequest is accepted only after the version,
  session id, cipher suite, compression and extension checks, and the downgrade-sentinel and HRR
  rules (T12–T14, T19). The client reaches the connected state only on EncryptedExtensions,
  Certificate, CertificateVerify, Finished, in that order (T15). On that path, unless
  certificate checks are switched off (`--insecure`, `insecure := true`), the chain was
  non-empty and accepted by `X509.validate`; the CertificateVerify verified under the leaf key,
  over the right transcript, with an RSA-PSS or ECDSA scheme; and the Finished equals
  `HMAC(finished_key, transcript hash)` (T15–T18).
- **Server:** `serverChoice` accepts only a well-formed TLS 1.3 ClientHello whose offer includes
  our suite, our signature scheme and a usable key share (T23). It answers a HelloRetryRequest
  exactly when supported_groups lists X25519 or P-256 but no usable share was sent (T23d), and
  then accepts only a second ClientHello with one share for that group and no early_data (T23e).
  Records that fail to decrypt while early data was offered are skipped up to 64 KiB (T23f). The
  flight is
  EncryptedExtensions, Certificate, CertificateVerify, Finished, signed with the negotiated scheme
  (T24, T25). Only a correct client Finished completes the handshake (T26).
  `Server.acceptWith` chooses among the identities the application lists for the SNI name with
  `serverDecide`: the key's scheme must be offered and its leaf must allow digitalSignature; a
  chain signed only with advertised algorithms (signature_algorithms_cert, else
  signature_algorithms) is preferred, a SHA-1 chain is used only as RFC 9846 §4.5.2.2 allows,
  otherwise handshake_failure (T43). After a HelloRetryRequest the second ClientHello must keep
  server_name and the signature algorithm lists (T48).
- **CertificateRequest, ignored fields, records sent:** the client accepts one CertificateRequest
  after EncryptedExtensions and answers with an empty Certificate and Finished (T42); unknown
  suites, unknown extensions and legacy_version do not change the server's decisions (T45);
  fragments, alerts, record types and versions sent (T46); missing_extension, certificate entries
  and server_name (T47); middlebox CCS and SSL 2.0 hellos (T48).
- **Key schedule:** HKDF-Expand-Label and the key schedule match the RFC 9846 §7 formulas
  (T10, T11).
- **The engine acts on the decisions (T69–T75, in the engine model):** both sides' handshake
  readers drop a compatibility change_cipher_spec and abort with unexpected_message on any other
  one, on a protected change_cipher_spec, on records interleaved with a partly received
  handshake message and on a ServerHello, ClientHello or Finished that does not end its record;
  every alert `authStep`, `helloStep`, `checkFirstMessage` and `checkClientFinished` decide is
  sent (T69, T70). What is sent ends at a record boundary, with record version 0x0301 only for
  the initial ClientHello (T71). A successful `serverAccept` sent at most one HelloRetryRequest,
  the ServerHello with a fresh random, and one sealed EncryptedExtensions, Certificate,
  CertificateVerify, Finished, and returns only after a verified client Finished, with the
  application keys installed (T72); `clientConnect` returns only after the server flight was
  authenticated and, unless `insecure`, the chain validated for the host (T73). After a failure
  nothing is sent or received (T74). After the handshake a plaintext or interleaved record fails
  the connection, and the receiving key changes only through a received KeyUpdate (T75).

### X.509 (`LeanTLS/Spec/X509Props.lean`, for all inputs)

- `X509.validate_sound`: every chain `validate` accepts is a `ValidPath`. The leaf is the first
  certificate sent; it is inside its validity period, has no unknown critical extension, names
  the host (an IP address host only by an iPAddress entry with the same bytes, `nameOk_ip`), allows
  serverAuth and, if it has keyUsage, digitalSignature. Above it is a path of at most 8 certificates the server sent,
  each one signed by the next one's key with matching names. Every issuer is a CA (`cA=TRUE`,
  `keyCertSign` if `keyUsage` is present), inside its validity period, without unknown critical
  extensions, with serverAuth or anyExtendedKeyUsage if it has extendedKeyUsage, whose name
  constraints the leaf's names satisfy (`CaValid`, `NcOk`), and with `pathLenConstraint` at
  least the number of intermediates below it. The top certificate is a trusted root, or is
  signed by a trusted root's key and that root is itself a `CaValid` CA (`validate_cas`).
  Signature verification itself is used as a black box here.
- `X509.validate_pathLen`, `pathLen_at`, `pathLenOk_iff`: the CA at position `k` of an accepted
  path (k intermediates below it) has `pathLen ≥ k`, as RFC 5280 requires.
- `X509.hostMatches_iff`: the exact hostname rule. A certificate name matches a host iff, after
  ASCII lowercasing and dropping one trailing dot, either the name has no `*` or empty label and
  equals the host, or the name is `*.rest` with `rest` having at least two labels (none `*` or
  empty) and the host is one non-empty label, then `.`, then `rest`. No IDN rules. IP hosts do
  not go through this rule at all (`nameOk_ip`, `nameOk_dns`).
- Certificate parsing (`LeanTLS/Der/`, `LeanTLS/Spec/X509Parse.lean`, T35–T38): `Der.decode_iff`
  and `Der.parseCertificate_iff` state that the DER parser and the certificate decoder accept
  exactly the X.690 DER encodings of well-formed values and RFC 5280 certificates, written as a
  separate encoder (`Der.Value.encode`, `Der.certV`); non-minimal and indefinite lengths, the high
  tag form, explicit DEFAULT values, trailing bytes, impossible dates and an outer
  signatureAlgorithm different from the TBS one are rejections. `X509.parse_tbs`: the signed
  bytes are exactly the TBSCertificate. `X509.parse_exts_wf`: basicConstraints, keyUsage,
  subjectAltName, extendedKeyUsage and nameConstraints are well formed in every accepted
  certificate, critical or not (a malformed one is a rejection, not "absent"); any other critical
  extension ends up in `unknownCritical`. `X509.parse_rsa_key`, `parse_ec_key`: rsaEncryption
  keys with NULL parameters, 1024–8192-bit modulus, odd exponent below 2^32; P-256/P-384 points
  on the curve (`Der.decodePoint_iff`, SEC1 §2.3.4). `X509.parse_signedBy_alg`: no MD5 or SHA-1
  certificate signature is ever accepted.
- `X509.matchLabels_wild_suffix`, `matchLabels_wild_one`, `matchLabels_wild_not_parent`,
  `matchLabels_wild_tld`: a wildcard stands for exactly one non-empty label, the other labels
  must be the pattern's, it never matches the bare parent domain, and `*.com` matches nothing.
- `X509.validate_sigChecks`: whatever the server sends, path building does at most `9 · (8 + R)`
  signature checks for `R` trusted roots (it looks at no more than 8 certificates after the leaf,
  checks each (certificate, issuer) pair once, and searches breadth-first without revisiting a
  certificate). A looping or mutually-issuing chain cannot make the client search exponentially.

### Keys and signatures (for all inputs)

- `identity_ofPem_matches` (`Spec/Server.lean`): if a certificate/key pair loads, the key is a
  consistent key pair (`PrivKey.KeyOk`: RSA `n = p·q`, `3 ≤ e < n`, `1 ≤ d < n`,
  `e·d ≡ 1 mod lcm(p−1, q−1)`; P-256 `1 ≤ d < n` and the public point is `d·G` and on the curve),
  its public half is the leaf certificate's key, a load-time self-test signature verified, and
  every CertificateVerify the identity produces passes LeanTLS's own verifier with the leaf key.
- `Sign.certVerify_verifies`: the server checks each signature with LeanTLS's own verifier before
  sending it, so it never sends one LeanTLS's own verifier would reject (and a faulty computation
  is never sent out). T24 then fixes where that signature goes in the flight.
- Side-channel hardening changes nothing functionally:
  - `EC.Curve.smulFixed_eq_smul`: the fixed-iteration scalar multiplication returns exactly the
    same Jacobian point as the variable-time one for every scalar `< 2^bits`.
  - `Sign.ecdsaSign_eq_ref`: the ECDSA signer returns exactly what the unhardened signer
    returned, for every curve, key and digest. On P-256 it runs on fixed-width digits
    (`ecdsaSignP256_eq`); `Sign.ecdsaSign_def` (now a theorem, no longer `rfl`) still states the
    previous body, and `Sign.p256Tail_def` (`rfl`) states the digit code, so a signer changed to
    compute on `Nat` needs that statement changed (the functional theorems would not notice).
  - `X25519.x25519_eq_nat`, `EC.p256PublicCT_eq`, `EC.p256SharedCT_eq`, `EC.p256PubOfScalar_eq`:
    the fixed-width X25519, P-256 key share, shared secret and public point return exactly the
    `Nat` reference functions.
  - `Sign.pssSign_eq_ref`, `blindedPow_eq`: blinded RSA-PSS signing returns the same signature as
    unblinded signing. `RSA.powModCT_eq_pow`, `RSA.powMod_eq`: both exponentiations compute
    `b ^ e % m`.
- Operation traces (model: `LeanTLS/Leak.lean`; T59–T61). Each secret-handling function is
  written once over a monad with a `tick` operation; the binaries run it in `Id`, where `tick`
  does nothing, and the theorems run the same code in a monad that records every operation and
  memory index. Proved: the recorded sequence is the same for every value of the secret:
  - `EC.Curve.smulFixed_trace` (every scalar and point), `X25519.ladderXZ_trace` (every scalar and
    u-coordinate), `RSA.powModCT_trace_eq` (every exponent of the same bit length);
  - `ctEq_trace`, `Poly1305.macFast_trace`, `GCM.ghash_trace`, `GCM.keystream_trace`,
    `AES.cipher_trace`, `AES.keyExpansion_trace` (lengths only).
  - `EC.Curve.smul_not_constant_trace`: the variable-time `smul` fails the model (scalars 2 and 3,
    of the same bit length, give different traces).
  - The secret elliptic-curve code runs on fixed-width digits with an abstract word type, so every
    operation on a secret is an event (T86–T92, see [Side channels](#security-notes)).
  - Not proved, and not true: constant time. The model does not see the cost of an operation:
    the RSA private-key operations use GMP-backed `Nat` arithmetic, whose time depends on operand
    sizes; the time of a single `UInt32` instruction and the compilers are not modelled. (Before
    the digit code, an independent measurement found `smulFixed`'s time falling by about 0.7 µs
    per leading zero bit of the nonce; see Side channels for the measurement now.)
- Signature verification soundness (`Spec/KeysProps.lean`):
  - `ecdsaVerify_sound`, `EC.Curve.ecdsaVerify_range`: an accepted ECDSA signature has
    `1 ≤ r, s < n` and satisfies `x(u1·G + u2·Q) ≡ r (mod n)` (SEC1 §4.1.4).
  - `verifyDer_sound`, `EC.Curve.decodePoint_sound`: the public key decodes to an affine point on
    the curve (P-256 ECDH key shares go through the same `decodePoint`).
  - `vp1_sound`, `verifyPkcs1_sound`: an accepted PKCS#1 v1.5 signature has exactly `k` bytes, is
    `< n`, and `s^e mod n` is exactly the EMSA-PKCS1-v1_5 encoding.
  - `verifyPssSalt_sound`, `verifyPss_sound`: an accepted RSA-PSS signature (any salt length;
    the hash length for CertificateVerify) passes every check of RFC 8017 §9.1.2 (length,
    trailer `0xbc`, zero top bits, zero padding then `0x01`, `H = Hash(0⁸ ‖ mHash ‖ salt)`).
  - `Requirements.cv_scheme_table`: which curve and hash each CertificateVerify scheme uses
    (0x0403 P-256/SHA-256, 0x0503 P-384/SHA-384, 0x0804/0x0805/0x0806 PSS with SHA-256/384/512).
  - `ctEq_true_eq`: the constant-flow comparison returns `true` only for equal arrays.

### LeanBrowse (`lbrowse`, for all inputs)

- `Chunked.decode_encode`: decoding the chunked encoding of non-empty chunks returns their
  concatenation. `Chunked.decodeRest_truncated`: a chunked body is accepted only after its
  zero-size last chunk, its trailer section and the final empty line have arrived; an accepted
  input cut anywhere before the end of the message is rejected.
- `parseResponse_content_length`: if a response without Transfer-Encoding is accepted and its
  `Content-Length` is `n`, its body has exactly `n` bytes. A shorter body is an "incomplete page"
  error. Bytes after the declared length are discarded (RFC 9112 §9.6), never read as a second
  response. `parseResponse_chunked`: the body of an accepted chunked response (other than
  204/304) is what the chunked decoder returns for bytes of that response, so
  `decodeRest_truncated` applies. The decoder that runs is `Chunked.decodeRestB`, the same
  decoder over a `ByteArray` (no list cell per byte); `Chunked.decodeRestB_eq` proves it computes
  exactly what `decodeRest` computes. `finishBody_size`, `Chunked.decodeRestB_size`: an accepted
  body is never larger than the bytes after the head, whatever chunk sizes the server announces;
  `readLoopStep_size`: reading goes on only while at most `maxResponseSize` (32 MiB) bytes are
  held.
- **When a missing close_notify is a truncation.** The read loop is the pure step function
  `readLoopStep` run by `tlsReadResponse` (TLS) and `recvAll` (plain http):
  - `framing_complete_shown` (with `readLoopStep_complete`, `responseComplete_accepted`): once
    the bytes read are a complete response by their own framing (`Content-Length` reached,
    chunked last chunk and trailer end, or 204/304), reading stops and the page is accepted. The
    transport is not read again, so a later TCP EOF without close_notify, a close_notify or an
    error cannot change the page.
  - `readLoopStep_broken_incomplete`, `finishRead_broken`: a broken read (TLS: EOF without
    close_notify, bad record, alert, ...) is reported only while the framing does not yet say the
    response is complete, and a broken read is never shown as a page: that is a truncation.
  - `readLoopStep_failed_complete`: a failed read after the bytes already hold a complete
    response (a chunked response followed by stray bytes, for example) ends the page as
    complete. `readResultOf_error`, `readResultOf_closed`: `tlsReadResponse` maps every TLS read
    error to a failed read, and only `none` (close_notify) to a clean close.
  - `closeDelimited_not_complete`: a body with neither length nor chunking is never complete by
    framing, so it is shown only after a clean end (`ReadEnd.closed`: TLS close_notify, or TCP EOF
    for plain http). `finishRead_ok`: a page is accepted only if `parseResponse` accepts all the
    bytes read and the connection was not broken.
- `nextHop_no_downgrade`: a redirect from an https page is followed only to an https URL.
  Redirects to http are refused and shown; the user can still open the URL with `g`. At most 8
  redirects are followed; `fetchLoop` recurses structurally on that budget.
- `requestTarget_no_dot_segments` (with `requestTarget_no_dotdot`): for every URL, typed, linked or
  redirected to, the path lbrowse requests has no `.` or `..` segment and no percent-encoded
  spelling of one (`%2e`, `.%2e`, `%2e.`, `%2e%2e` in any case). "Path" means the part of the
  request-target before the first `?`; the query is sent unchanged.
  `requestTarget_no_dot_spellings` lists the spellings explicitly. `removeDots_no_dotdot` and
  `removeDots_no_dot` are facts about the segment-list helper.
- `requestTarget_no_crlf`, `normalizePath_visible`, `cleanHost_no_crlf`: the request-target is
  visible ASCII (space, CR, LF, controls and non-ASCII are percent-encoded), and the `Host:` value
  contains only letters, digits, `-`, `.` and `_`. Text from a URL cannot add a header line or
  break the request line.
- `Html.render_no_control`, `Term.isControl_iff` (the controls are U+0000–U+001F,
  U+007F–U+009F and the format characters of `Term.isFormat_iff`): the rendered title, lines and
  link targets contain no C0 control, DEL, C1 control (ESC, CSI, OSC, BEL, CR, LF, ...) or
  invisible format character except TAB. `Html.render_no_format`, `screen_no_format`: no bidi
  embedding, override, isolate or mark (U+202A–U+202E, U+2066–U+2069, U+200E, U+200F, U+061C),
  zero-width character (U+200B–U+200D, U+2060–U+2064, U+FEFF), line/paragraph separator or tag
  character reaches the screen, so a link cannot display one host and lead to another. Controls
  in text are shown as visible stand-ins (`␛`, `␇`, `�`, ...), and link targets drop them.
- `pickLink_spec`, `pickLink_zero`: typing `n` follows the link shown as `[n]`; `0` follows
  nothing.
- `Term.Doc.plain_ok`, `screen_safe`, `dump_safe`: everything lbrowse prints is a `Doc`, a list of
  segments whose text is sanitized when it is built. Its plain output (used when stdout is not a
  terminal or `NO_COLOR` is set) contains no control character except TAB and the line breaks
  lbrowse inserts itself. `Term.seg_no_newline`: a server string cannot start a new line.
  `Term.Doc.ansi_ok`: colour output adds only ESC, and every ESC belongs to one of five fixed SGR
  codes. This covers titles, page text, links, URLs, status lines, content types and error
  messages, so a page cannot overwrite the "🔒 certificate verified" line or set the terminal
  title.

### Specs: known-answer cases as theorems

- `LeanTLS/Spec/Kernel.lean`: SHA-256, SHA-384, SHA-512, HMAC, ChaCha20, Poly1305 and X25519
  vectors (FIPS 180-4, RFC 4231, RFC 8439, RFC 7748). Checked by the Lean **kernel**
  (`decide +kernel`), so the compiler is not trusted.
- `LeanTLS/Spec/Native.lean`: long-key HMAC, HKDF, the full RFC 8439 AEAD vector and a tamper check.
- `LeanTLS/Spec/RFC8448.lean`: the RFC 8448 §3 handshake trace: shared secret, handshake and
  master secrets, traffic keys, both Finished MACs, application secrets, and message parsing.
- `LeanTLS/Spec/Signatures.lean`: the P-256/P-384 base points are on their curves
  (kernel-checked) and have order `n`; ECDSA and RSA signatures made by OpenSSL verify, and
  tampered ones do not.
- `LeanTLS/Spec/X509.lean`: example.com's real chain validates at a fixed date and fails for a
  wrong host, for a wildcard used across two labels, after expiry, without roots, and with one
  flipped signature bit. Chains made with OpenSSL: Root → A(pathLen 0) → B(CA) → leaf is rejected
  and Root → A(pathLen 0) → leaf accepted, in any order and with extra certificates; an issuer
  without the CA bit, an expired intermediate and a root impostor (right name, other key) are
  rejected; eight mutually issuing CA certificates are rejected quickly. A CA with a critical
  nameConstraints, an explicit `cA=FALSE` issuer, a clientAuth-only leaf, a leaf whose keyUsage
  lacks digitalSignature, and a dNSName "127.0.0.1" for the host 127.0.0.1 are rejected; iPAddress
  entries (IPv4 and IPv6) and RSASSA-PSS chains (SHA-256/384/512, salt 20 and hash length) are
  accepted, a flipped PSS signature bit is not. RFC 8448's
  CertificateVerify verifies. RFC 6125 hostname cases and P-256 key agreement.
- `LeanTLS/Spec/Server.lean` (kernel-checked): the RFC 6979 §A.2.5 vector for ECDSA P-256 /
  SHA-256 through the hardened signer, and the DER encoding parses back; keys a broken loader
  would accept are rejected (private exponent 1, `n ≠ p·q`, EC public point not `d·G`, scalar
  `≥ n`). For all ClientHellos (`negotiate_accept`): the server accepts only TLS 1.3,
  ChaCha20-Poly1305, a signature scheme the client offered and a key share the client sent with
  the right size for X25519 or P-256; without TLS 1.3 on offer the answer is `protocol_version`.
  The client's ClientHello parses with the server's parser, and the server's ServerHello with the
  client's.
- `LeanTLS/Spec/KeysProps.lean` (`native_decide`): OpenSSL-made RSA and P-256 test keys and
  certificates load; an RSA key with one changed byte in `d` and crossed certificate/key pairs are
  rejected; `smulFixed` computes OpenSSL's public point; an RSA-PSS CertificateVerify passes the
  LeanTLS's own verifier.
- `LeanBrowse/Spec/Examples.lean`: URL resolution, chunked decoding, HTTP response parsing, the
  read loop's stop rule (Content-Length, chunked, short body, close-delimited) and HTML rendering,
  with one case for each closed hole: a short `Content-Length` body, unterminated chunked bodies,
  ESC/BEL/CSI in titles and text, controls in hrefs, CRLF in a link, percent-encoded `..`,
  backslash paths, query vs path, bad hosts and ports, and an https → http redirect.

Specs marked `native_decide` (`Native`, `RFC8448`, most of `Signatures` and `X509`,
`KeysProps`' vectors, `LeanBrowse/Spec/Examples`) also trust Lean's compiler, and `#print axioms`
shows this. All of them are closed known-answer cases; none of the "for all inputs" theorems
above uses `native_decide`. They were too heavy for the kernel on a 3 GB build machine, or they
work on `String`s, which the kernel does not evaluate.

### What is trusted, not proved

- **The IO shell, not the connection logic.** The connection logic (handshakes, writes, reads,
  KeyUpdate, close, alerts, deadlines) is one program per operation over an effect interface
  (`Prog` in Client.lean). `connect`, `accept` and every `Conn` operation run it through the one
  interpreter `Prog.interp`; the pure model `Model.run` is that interpreter with pure effects, and
  T28–T34 prove whole-connection properties in it for every input stream, random tape and clock
  (first flight, second ClientHello, sequence numbers and keys, KeyUpdate, close_notify, silence
  after failure, end-of-data only after close_notify, deadlines, well-formed records on every send
  path). Trusted: that the socket/transport effects send and receive the bytes given, in order;
  that `recv ms` returns within about `ms` milliseconds; the clock; `IO.Ref` used by one task at a
  time. T69–T75 prove that the handshake readers act on the proved decisions and the shape of a
  successful server and client handshake. Still by reading: that lbrowse prints only through
  `Term.emit`/`Term.emitErr`.
- **Key erasure (RFC 9846 §6, row 244).** Lean cannot state it: values are immutable and freed by
  reference counting, and the language has no notion of a memory location being overwritten, so
  "the key bytes are gone from memory" is not a proposition about a Lean program. What Lean can
  state is proved: after a failure every operation refuses before touching the keys and sends
  and receives nothing (T74), and a new connection starts from a fresh state whatever an old one
  held (T28). Trusted: the runtime frees the key buffers when unreferenced; it does not zero them.
- **The TLS message parsers** are not specified as a whole: every protocol theorem is about the
  parsed `ServerHello`, `ClientHello` or extension types. `parseServerHello`, `parseClientHello`,
  and `parseCertificateCtx` are trusted, apart from the facts proved about them
  (`run_ok`, `parseServerHello_isHRR`, `parseCertificateCtx_ctx`). The certificate parser
  (`X509.parse`) is no longer in this list: it is specified and proved (T35–T38). Names are
  compared by `Der.nameMatch`, proved equal to `Der.NameMatch` (T66): RFC 5280 §7.1 as a
  documented strict subset (SET OF order inside an RDN ignored; ASCII case and space folding
  for PrintableString/UTF8String; no Unicode normalisation, so such names fail closed). PEM/base64 is no longer in this list either: the strict
  RFC 7468 / RFC 4648 reader is proved against an encoder specification (T65; explanatory text
  between blocks is allowed, but never a line containing `-----`, and a bad block fails the
  whole file). The private-key parsers in `Sign.lean` (PKCS#1/SEC1/PKCS#8, server side) read
  through the proved DER decoder and return exactly the encoded key (T67); their result is
  still checked against the certificate's key (`identity_ofPem_matches`). That the server is
  started with an `Identity` from `Identity.ofPem` is by reading: no binary in this repository
  constructs a `Server.Identity` (the executables are `tlsget` and `lbrowse`).
- **The cryptographic primitives** are taken as given by the protocol theorems, and are proved
  separately against specifications written from their standards (octet lists and natural
  numbers, independent of the code): SHA-256/384/512 (FIPS 180-4, T62), AES-128 and GCM (T49,
  T50), ChaCha20, Poly1305 and the AEAD (RFC 8439, T76), HMAC, HKDF, the key schedule, traffic
  keys and Finished (RFC 2104, RFC 5869, RFC 9846 §7, T77), X25519 (RFC 7748 §5, T78), P-256 ECDH
  (RFC 9846 §7.4.2, T79), RSASSA-PKCS1-v1_5 and RSASSA-PSS verification (RFC 8017, T63), ECDSA
  verification (SEC 1 §4.1.4, T64), and every certificate signature path building accepts (T68).
  Signing: every ECDSA signature the server makes on P-256, P-384 or P-521 verifies (T82), and
  every RSASSA-PSS signature verifies (T83). Still assumed: that the RSA key's `p` and `q` are
  prime (T83 has it as a hypothesis). The key loader's check is proved sound (T104): a key is
  accepted only with `n = p·q`, `p ≠ q`, `e·d ≡ 1 mod lcm(p−1, q−1)` (λ(n) for prime `p`, `q`)
  and the file's CRT values equal to `d mod (p−1)`, `d mod (q−1)` and `q⁻¹ mod p`, and every
  signature the server sends passes the verifier before it is sent. Primality is not checked at
  load time: a Pratt certificate needs the factorisation of `p − 1`, which the key file does not
  carry, an ECPP certificate for a 1024-bit prime would have to come from an external tool, and a
  probabilistic test proves nothing; a composite `p` or `q` can only make signing fail, never
  send a wrong signature.
- **Mathlib, proof-only.** The elliptic-curve group law (associativity), `k·P` as repeated
  addition, the P-521 group order's primality and the two signing theorems are in the library
  `LeanTLSMath`, which imports Mathlib (v4.36.0, the same Lean toolchain). No executable imports
  it, so `tlsget` and `lbrowse` contain no Mathlib code. The specification's point addition is
  proved equal to Mathlib's Weierstrass point addition (`LeanTLSMath.ψ_add`), so the group law
  comes from Mathlib's proof (T80). P-521's `n` is proved prime by a kernel-checked ECPP
  certificate (24 steps, checked by `decide +kernel`; the checker's soundness is proved with
  Mathlib's group), and `n·G = O` on all three curves by a kernel run (T81); with it P-521
  verification holds with no hypothesis (`LeanTLSMath.P521.verifyDer_P521'`; T64 in the main
  library, which cannot import Mathlib, still states P-521 under the hypothesis `Fermat n`). Cost: `lake exe cache get` fetches
  Mathlib's prebuilt files, about 7.3 GB on disk (7.0 GB of it Mathlib); Mathlib is not compiled
  locally. `LeanTLSMath`'s own 7 modules then build in about 13 s (the build host, 4 threads).
  `lake build tlsget lbrowse` does not need Mathlib built, but `lake` fetches the package.
- **Randomness and the clock:** "`IO.getRandomBytes` returns uniformly random bytes" is trusted
  (ephemeral keys, randoms, session ids, PSS salts). In the model the random tape is an input and
  T30 proves every fresh value is its own disjoint tape segment of the exact length, never
  reused. The clock (`unixMs`: deadlines; `/1000` for certificate validity) is trusted.
- **The compiled binary:** the Lean compiler, the C compiler, the Lean runtime and the GMP-backed
  `Nat` externs are trusted for all running code, not only for `native_decide` specs.
- **Timing is not expressible in Lean.** The side-channel theorems are about the operation-trace
  model. The elliptic-curve secrets run on 32-bit words whose instruction timing is trusted (Lean
  and C compilers, CPU); RSA private-key arithmetic is GMP-backed `Nat` and variable-time.
- **`native_decide` specs** trust the Lean compiler as well as the kernel (see above).
- **Plain http** is not authenticated, so truncation of a close-delimited http body cannot be
  detected.

### Remote proof checking

`vd.sh` and `build-local.sh` split the work between two machines. A remote Linux box (host alias
`VD`) checks the proofs and generates C. `leanc` then compiles that C on your machine:

```sh
./vd.sh push && ./vd.sh build && ./build-local.sh   # → build-local/lbrowse, build-local/tlsget
```

With this path the proofs are checked, and the C is generated, on the remote machine: you then
trust that machine and the copy back. "Checked on your machine" holds only for `lake build` run
locally.

## Security notes

**Holes closed in this version** (each with the theorem or spec that now covers it):
- RFC 9846: 40 code defects in the client and server (numbered in
  [`docs/rfc9846-coverage.md`](docs/rfc9846-coverage.md), history section; 23 before the re-reviews, 17 after),
  from unchecked session-id echo and missing downgrade-sentinel and HelloRetryRequest checks to
  EOF without close_notify being reported as a clean end, a server that never sent a
  HelloRetryRequest, a client that sent no alerts and a server that sent plaintext alerts after
  the ServerHello. The requirements are T1–T85 ([index](docs/requirements-index.md)).
- X.509 (der stream, after the independent review): non-critical nameConstraints were ignored
  (now enforced for dNSName and iPAddress in every CA, the trust anchor included, critical or
  not; a CA with another constraint form is rejected); a trust anchor that signed another
  certificate did not have to be a CA (now it must pass the same checks as an intermediate); an
  intermediate's extendedKeyUsage was not checked (now serverAuth or anyExtendedKeyUsage); the
  outer signatureAlgorithm was not compared with the TBS one; RSA keys and exponents were
  unbounded (now 1024–8192 bits, `e < 2^32`); malformed keyUsage/extendedKeyUsage were read as
  absent and month 13 was accepted; BER and non-DER encodings were accepted. Theorems:
  `validate_cas`, `parse_wf`, `parse_exts_wf`, `parse_rsa_key`, `poolOf_keys` (T36–T40b).
- X.509: a pathLenConstraint off-by-one let a pathLen-0 CA have a sub-CA below it
  (`validate_pathLen`); path building could be made to search about n^7 paths with a looping chain
  (now breadth-first over at most 8 certificates, `validate_sigChecks`); wildcard names with an
  empty label after `*` are rejected (`hostMatches_iff`); IP hosts were compared with dNSName
  entries (now iPAddress only, `nameOk_ip`); a leaf whose keyUsage lacks digitalSignature was
  accepted (now `LeafValid.digitalSignature`); RSASSA-PSS certificate signatures were refused.
- Keys: a private key only had to "match" its certificate's public key, so an RSA key with
  private exponent 1 or a changed `d` loaded; now the whole key pair is checked and a test
  signature must verify (`identity_ofPem_matches`).
- LeanBrowse: a body shorter than its `Content-Length` was shown as a page, and server text could
  send terminal escape codes. Now framing is enforced, every printed string is sanitized, the
  request-target is percent-encoded visible ASCII with dot segments (including `%2e` spellings and
  backslashes) removed, the Host value is restricted, and https → http redirects are refused; see
  [LeanBrowse](#leanbrowse-lbrowse-for-all-inputs).

**Side channels.** Lean cannot state time. What is proved is about an operation-trace model
(`LeanTLS/Leak.lean`); the rest is code changes with functional-equivalence proofs.

*Proved (T86–T92, `LeanTLS/Requirements/CT.lean`).* The secret-key operations of the elliptic
curves run on fixed-width digits (`LeanTLS/CT`):
- The code is written over an abstract word type whose only operations are the `Machine`
  instructions (multiply-accumulate, add/subtract with carry, xor, or, masked select, non-zero
  mask, bit mask, byte, pack). It cannot branch on a secret word, index memory with it or turn it
  into a `Nat`. The one instance (`tickMachine`, 32-bit `UInt32`) records an event for every
  instruction, so every operation on a secret is in the trace by construction (T91).
- Field arithmetic: Montgomery multiplication, modular add/sub and public-exponent powers on 8
  digits, proved to compute mod p (T86) for GF(2²⁵⁵−19), P-256's field and P-256's group order.
- X25519: masked ladder (255 steps, swaps by masks, scalar bits read from the key bytes with
  `Machine.bit`), proved equal to the `Nat` ladder (`x25519_eq_nat`) with the same events for
  every key and u-coordinate (T88).
- P-256: Jacobian double and add compute every case (∞ operands, `P = Q`, `P = −Q`) and select
  the result with masks; proved equal to `EC.Curve.double`/`add`, which represent the SEC 1 group
  law (T87). Scalar multiplication: always 256 steps over the scalar's digits (T92), so the time
  no longer depends on leading zero bits. Key shares and ECDH (`EC.p256PublicCT`,
  `EC.p256SharedCT`), the key-pair check (`Sign.ecPub`) and the ECDSA nonce multiplication use it,
  proved equal to the `Nat` functions and with the same events for every scalar and point (T89).
- ECDSA P-256 signing (`Sign.ecdsaSignP256`): RFC 6979 candidates become digits with
  `Machine.pack`; `1 ≤ k < n` is a mask; `r = x mod n`, `k⁻¹ = k^(n−2)` and `s = k⁻¹(e + r·d)` are
  digit operations mod `n`. Proved to return exactly `ecdsaSignRef`'s signature (T90).
- Each binding from the binaries to this code is pinned by a statement a change would break
  (`Client.keyShare_def`, `CT.p256PublicCT_def`, `Sign.ecdsaSign_P256`, `Sign.p256Tail_def`,
  `X25519.x25519_run_eq`). Nine mutants (a `Nat` operation on a secret in X25519, P-256 ECDH and
  ECDSA, a branch on a secret inside the digit code and in a wrapper, a skipped step, an
  instruction without an event, a dropped exceptional case, a weakened nonce check) all fail to
  build.
- Measured on the build host (Linux x86-64), `d·G` for scalars with 0 to 248 leading zero bits:
  before, `smulFixed` on `Nat`, 2051 µs with none and 1785 µs with 248 (about 1.1 µs less per
  zero bit); now, on digits (`Sign.ecPub`, 80 interleaved rounds), 49450–49557 µs for every
  count, no trend (0: 49520 µs, 248: 49518 µs).
- Cost (same host, medians): X25519 0.96 → 11.7 ms; P-256 key share 2.1 → 49.5 ms and shared
  secret 4.1 → 49.4 ms; ECDSA P-256 signature 2.3 → 50.9 ms; RSA-PSS unchanged (11.9 ms).
  `tlsget` against a local OpenSSL server (process start, handshake, certificate check): 61 →
  83 ms with X25519, 74 → 181 ms with a P-256 HelloRetryRequest. Bulk transfer is unchanged:
  8 MiB in 0.35 s → 0.39 s (ChaCha20-Poly1305) and 5.5 s → 5.7 s (AES-128-GCM), the difference
  being the handshake.

*Remaining, not proved and partly not true:*
- RSA private-key operations stay on GMP-backed `Nat` (blinded base `u·m` and `u`, `u` from HKDF
  of the private exponent and the salt; `RSA.powModCT`: square, multiply and an arithmetic select
  for every exponent bit). A digit version was not done: the digit code keeps its digits in a
  `List`, and a 2048-bit exponentiation (64 digits, about 4100 Montgomery products of 8192
  multiply-accumulates each, some 40 times the work of a P-256 multiplication) would take about
  2 s at the measured P-256 rate, twice per blinded signature, against about 12 ms now. The
  remaining leak is GMP's: the time of a multiplication or reduction depends on the operands'
  limb counts, which differ only when a blinded intermediate has leading zero limbs
  (probability about 2⁻⁶⁴ per value), and on GMP's own code paths, which are not documented as
  constant-time.
- The long-term ECDSA key is no longer a `Nat` (T105): `PrivKey.ec` holds its 32 octets; the
  load check converts them to eight 32-bit digits, checks `1 ≤ d < n` with a digit mask (the old
  `d mod n` is gone: `d ≥ n` is refused) and computes the public point with the digit ladder;
  signing passes the digits to the Montgomery field and the octets themselves to RFC 6979's
  HMAC (`int2octets(d)`). Still on `Nat`: the DER and PEM decoding of the key file (once, at
  load). HMAC-DRBG output (RFC 6979) is bytes; the nonce never becomes a `Nat` on P-256. Other
  curves keep the `Nat` signer (`ecdsaSignNat`, blinded inverse) as a specification; the
  binaries sign only with P-256 keys. P-384 and P-521 are used only to verify public
  signatures, so there is no secret of theirs to move onto digits.
- Branches that remain, on values that are not secret or not secret any more: the RFC 6979 loop
  branches on the candidate mask (it shows only that a candidate was rejected, probability below
  2⁻³²); the result's "∞" mask (`k·G = ∞` cannot happen for `1 ≤ k < n`); `r = 0`/`s = 0` on the
  public signature.
- Not modelled: the time of a `UInt32` instruction (the Lean and C compilers, the CPU), caches,
  and the `List` cells that carry the digits (their shape depends only on lengths).
- No nonce blinding (`k + r·n`): with a fixed 256-step multiplication it is not needed for
  leading zeros, and keeping `ecdsaSign_eq_ref` would need the group law (`n·G = ∞`,
  associativity), which is not proved here.
- Verification (ECDSA, RSA), P-384 and P-521 stay on `Nat`: their inputs are public.
- AES: the S-box is a Boolean circuit and `xtime` has no branch, so no memory is read at a secret
  index; GHASH selects with masks (T59, unchanged).
- The ECDSA nonce is not blinded with a multiple of the group order (`k + r·n`); the group
  law needed to keep `ecdsaSign_eq_ref` is proved (T80), but the change is not made.

**Not checked at all:** certificate revocation (CRL/OCSP), name constraints on the
intermediates' own names (only the leaf's dNSName/iPAddress entries are checked against every
CA's constraints), primality of RSA `p` and `q` (T83 assumes it).

## Not done yet

- Revocation (CRL / OCSP).
- Name constraints of forms other than dNSName and iPAddress (directoryName, rfc822Name, URI): a
  CA that has one is rejected.
- Ed25519 signatures inside certificates; RSA keys with the id-RSASSA-PSS key OID (rsa_pss_pss).
- Session resumption and client certificates. The client has no certificate: it answers a
  CertificateRequest with an empty Certificate (RFC 9846 §4.5.2, `T42_final`); the server never
  requests one.
- Server: P-384 and Ed25519 certificate keys, encrypted private keys. Bulk throughput is bounded
  by pure-Lean ChaCha20 (about 30–45 MB/s).
- AES-128-GCM is slow: about 1.5 MB/s (8 MiB over loopback in 5.4 s against 0.3 s with
  ChaCha20-Poly1305), because the S-box is a 113-gate circuit evaluated byte by byte and the
  state lives in `ByteArray`s. TLS_AES_256_GCM_SHA384 (a SHOULD) is not implemented.
- RSA private-key operations on fixed-width digits (they still use GMP-backed `Nat`; see Side
  channels).
- Proofs that valid RSA keys always sign (needs Fermat/CRT) and that the ECDSA and X25519 formulas
  are the curves' group laws.
