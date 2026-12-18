# LeanTLS + LeanBrowse

LeanTLS is a TLS 1.3 client and server library written from scratch in Lean 4. LeanBrowse
(`lbrowse`) is a small terminal web browser built on it. The server side runs HTTPS in
[leannginx](https://github.com/Beneficial-AI-Foundation/leannginx). Everything compiles to native
code through C. The protocol logic, the certificate checks and the cryptographic primitives come
with Lean proofs that `lake build` checks. Tests are written as proofs too ("specs"): there is no
separate test suite.

> ⚠ **Research code, not production TLS.** Nobody has audited it, it does not check certificate
> revocation, it is much slower than OpenSSL or BoringSSL, and its RSA private-key operations are
> not constant-time. Read [Assumptions](#assumptions-trusted-not-proved) and
> [Known problems](#known-problems) before you rely on it.

- [Install](#install)
- [Use the browser: `lbrowse`](#use-the-browser-lbrowse)
- [Use the HTTPS fetcher: `tlsget`](#use-the-https-fetcher-tlsget)
- [Use LeanTLS as a library](#use-leantls-as-a-library)
- [Use LeanTLS as a server](#use-leantls-as-a-server)
- [What it supports](#what-it-supports)
- [Standards](#standards)
- [What is guaranteed, in plain words](#what-is-guaranteed-in-plain-words)
- [Compared with BoringSSL and OpenSSL](#compared-with-boringssl-and-openssl)
- [Assumptions (trusted, not proved)](#assumptions-trusted-not-proved)
- [Known problems](#known-problems)
- [Next steps](#next-steps)
- [Repository layout and specs](#repository-layout-and-specs)
- [More documentation](#more-documentation)

## Install

### The Mac download

On a Mac: `lbrowse` and `tlsget` are Terminal programs, not apps. Double-clicking one in Finder
does not work: macOS says it cannot be opened or is "not an app", even though it is signed with an
Apple Developer ID and notarized by Apple. Open Terminal and run it by its path, for example

```sh
/Volumes/LeanTLS/LeanTLS/bin/lbrowse lean-lang.org
```

from the opened disk image, or copy the folder to your home folder first
(`ditto /Volumes/LeanTLS/LeanTLS ~/LeanTLS`). The disk image has a `READ ME FIRST.txt` with these
steps.

### From source (macOS or Linux)

You need [elan](https://github.com/leanprover/elan), the Lean toolchain manager. The repository
pins Lean 4.36.0, and elan installs it on the first build. You also need a C toolchain, which
ships with Lean.

```sh
curl https://elan.lean-lang.org/elan-init.sh -sSf | sh     # if you don't have elan yet
git clone https://github.com/Beneficial-AI-Foundation/leantls
cd leantls
lake build                     # checks every proof and spec (a few minutes)
lake build tlsget lbrowse tlsserve   # builds the three binaries
mkdir -p ~/.local/bin && cp .lake/build/bin/lbrowse .lake/build/bin/tlsget ~/.local/bin/   # ~/.local/bin must be on PATH
```

The first `lake build` fails if any proof or spec fails. So a successful build means every
theorem in [SRC/DOC/proofs.md](SRC/DOC/proofs.md#whats-proved) was checked on your machine. To check
the proofs on a remote Linux machine and only compile locally, see
[Remote proof checking](SRC/DOC/proofs.md#remote-proof-checking).

### Root certificates

LeanTLS reads trusted roots from the PEM file `$SSL_CERT_FILE` if it is set. Otherwise:

- **macOS**: the roots that macOS itself trusts, read with Apple's `security` tool from the
  `SystemRootCertificates` keychain. A root marked "Never Trust" in Keychain Access is not used.
  Roots you added to a keychain yourself are not read: put them in a file and set `SSL_CERT_FILE`.
- **Linux**: the first system bundle it finds, such as `/etc/ssl/certs/ca-certificates.crt` (Debian,
  Ubuntu) or `/etc/pki/tls/certs/ca-bundle.crt` (Fedora, RHEL).

## Use the browser: `lbrowse`

```sh
lbrowse                                   # opens https://example.com
lbrowse https://en.wikipedia.org/wiki/Lean_(proof_assistant)
lbrowse news.ycombinator.com              # https:// is assumed
lbrowse --dump https://lean-lang.org      # print the page and its links, then exit
lbrowse --insecure https://localhost:8443 # skip certificate checks (testing only)
lbrowse --help                            # options and keys; --version prints the version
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
section, have arrived, and shows the page. If the connection breaks before that point, or a body
without length or chunking ends without close_notify, lbrowse reports "incomplete page" and shows
nothing (exit code 1 with `--dump`). This rule is proved (see
[SRC/DOC/proofs.md](SRC/DOC/proofs.md#leanbrowse-lbrowse-for-all-inputs)).

## Use the HTTPS fetcher: `tlsget`

```sh
tlsget example.com                        # GET / and print the raw HTTP response
tlsget github.com /about                  # another path
tlsget localhost / 8443                   # another port
tlsget --insecure localhost / 8443        # skip certificate checks
tlsget --help                             # usage; --version prints the version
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
| 2 | usage error: unknown option, a URL instead of a host name, invalid host name or port |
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
signature is invalid. `c.read` returns `none` only after the server's close_notify. A connection
closed without one throws `LeanTLS.truncationError` (RFC 9846 §6.1), and every other failure
throws too. `connect` takes `timeoutMs` (each read, default 30000) and `handshakeMs` (the whole
handshake, default 30000). Past the deadline the handshake fails with "handshake timed out" and
`c.read` throws "read timed out". Whether data that ended without close_notify is complete is the
application's decision (lbrowse uses HTTP framing).

`import LeanTLS` brings the whole library (the code only); `import LeanTLSProofs` brings every
theorem as well. Module names are unchanged by the repository layout below, so imports of single
modules (`import LeanTLS.Client`, `import LeanTLS.Spec.IOModel`, ...) keep working.

The pure building blocks can also be used on their own: `SHA256.hash`, `SHA512.hash384`, `hmac`,
`HKDF`, `AEAD.sealMsg`/`openMsg`, `X25519.x25519`, `RSA.verifyPss`, `EC.verifyDer`, `X509.parse`
and `X509.validate`.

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
nonces) or RSA keys (`rsa_pss_rsae_sha256`), from unencrypted PEM (`PRIVATE KEY`,
`EC PRIVATE KEY`, `RSA PRIVATE KEY`). `Identity.ofPem` checks that the key is a consistent key
pair, that its public half is the leaf certificate's key, and that a test signature verifies.
Every CertificateVerify is checked with LeanTLS's own verifier before it is sent. The callback
receives the SNI name, so different names can get different certificates. The server's `Conn.read`
follows the client's close_notify rule: `some none` only after close_notify.

### `tlsserve`, a worked example

[`TlsServe.lean`](SRC/LEAN/CODE/TlsServe.lean) fills in the two pieces the sketch above leaves open — a
`Transport` whose `recv` honours the timeout, and a listen loop — in about 70 lines. Build it
and serve a self-signed certificate on the loopback interface:

```sh
lake build tlsserve
openssl req -x509 -newkey ec -pkeyopt ec_paramgen_curve:prime256v1 \
  -keyout key.pem -out cert.pem -days 30 -nodes \
  -subj "/CN=localhost" -addext "subjectAltName=DNS:localhost"
.lake/build/bin/tlsserve cert.pem key.pem 8443 &
```

Then point clients at it. `-n N` serves `N` connections and exits, so scripted tests don't leave
a server behind.

```sh
curl --cacert cert.pem https://localhost:8443/              # hello from LeanTLS
curl --cacert cert.pem --curves P-256 https://localhost:8443/        # P-256 key share
openssl s_client -connect 127.0.0.1:8443 -CAfile cert.pem -tls1_3    # Verify return code: 0 (ok)
SSL_CERT_FILE=cert.pem .lake/build/bin/tlsget localhost / 8443       # LeanTLS on both ends
openssl s_client -connect 127.0.0.1:8443 -tls1_2            # rejected: alert 70 protocol_version
```

`tlsserve` binds `127.0.0.1` only. It exists to exercise the server handshake against other
implementations, not to serve traffic: this is research code and its arithmetic is not
constant-time.

## What it supports

- **Protocol:** TLS 1.3 only, client and server. A TLS 1.2 client gets `protocol_version`.
- **Cipher suites:** `TLS_CHACHA20_POLY1305_SHA256` (preferred, because it is much faster here)
  and `TLS_AES_128_GCM_SHA256`.
- **Key exchange:** X25519, or P-256 after a HelloRetryRequest.
- **Server signatures accepted by the client:** ECDSA P-256/P-384 and RSA-PSS in
  CertificateVerify. In certificates also RSA PKCS#1 v1.5 and RSASSA-PSS; no MD5 or SHA-1.
- **Server keys:** ECDSA P-256 and RSA.
- **Early data** offered by a client is skipped (up to 64 KiB), never accepted.

Tested by hand against Cloudflare, Google, GitHub, Wikipedia, Hacker News, example.com and
lean-lang.org, against `openssl s_server` (HelloRetryRequest, RSA-PSS, wrong hostname, expired
certificate, untrusted root), and as a server with curl, OpenSSL `s_client`, Python's `ssl` and
Go's `crypto/tls`. The test logs are not in the repository. The full module map is in
[SRC/DOC/proofs.md](SRC/DOC/proofs.md#whats-implemented).

## Standards

"Proved" means a Lean theorem, checked by `lake build`, that holds for every input. Details and
theorem names are in [SRC/DOC/proofs.md](SRC/DOC/proofs.md).

| Standard | What | How far |
|---|---|---|
| RFC 9846 (TLS 1.3; obsoletes RFC 8446) | client and server | 331 MUST-level sentences. 111 do not apply (features LeanTLS does not have). Of the 220 that apply, 219 are proved and 1 is implemented but not proved. None is missing. See [coverage](SRC/DOC/rfc9846-coverage.md). |
| RFC 8448 (TLS 1.3 example traces) | §3 handshake | checked byte for byte as a known-answer spec |
| RFC 5280 (X.509) | certificate parsing and path validation | proved; no revocation; name constraints only for DNS names and IP addresses |
| RFC 6125 | hostname matching | proved exact rule; no internationalised names (IDN) |
| X.690 DER, RFC 7468 / RFC 4648 PEM | certificate and key file decoding | proved: accepts exactly the valid encodings |
| RFC 8439 | ChaCha20-Poly1305 | proved against the RFC |
| FIPS 197, NIST SP 800-38D | AES-128-GCM | proved; AES-256-GCM not implemented |
| FIPS 180-4 | SHA-256, SHA-384, SHA-512 | proved |
| RFC 2104, RFC 5869 | HMAC, HKDF, TLS key schedule | proved |
| RFC 7748 | X25519 | proved; same operation sequence for every key |
| SEC 1 / FIPS 186-5 | ECDSA P-256, P-384, P-521; P-256 ECDH | verification proved on all three curves; signing proved (the server signs with P-256 only) |
| RFC 6979 | deterministic ECDSA nonces | implemented; the RFC test vector is checked |
| RFC 8017 | RSA PKCS#1 v1.5 and PSS | verification proved; PSS signing proved if `p` and `q` are prime; not constant-time |
| RFC 4055 | RSASSA-PSS in certificates | verification proved |
| RFC 9112, RFC 3986 | HTTP/1.1 framing, URLs (lbrowse) | truncation rule proved; URL resolution implemented |

## What is guaranteed, in plain words

- **Memory safety.** The library is written in Lean, a memory-safe language: no buffer overflow,
  no use-after-free in LeanTLS's own code. The Lean runtime and GMP underneath are C and trusted.
- **The TLS 1.3 protocol logic follows the RFC for every input.** Handshake (both sides), record
  layer, key schedule, KeyUpdate, closing and alerts are proved against the RFC 9846 MUST
  sentences: any server, any client, any byte stream. Every connection runs through one small
  interpreter, and whole-connection properties are proved for that interpreter with any input,
  randomness and clock.
- **Certificate checks.** Every chain the client accepts is a valid path to a trusted root under
  the RFC 5280 rules LeanTLS implements (validity dates, CA flags, path length, key usage, name
  constraints, hostname). No server can make the path search loop or blow up.
- **The cryptography matches its standards.** Hashes, MACs, AEADs, key exchange and signature
  checks are proved equal to specifications written from the standards. The server checks every
  signature it makes before sending it, and refuses to load a key that does not match its
  certificate.
- **Constant operation sequence, in a model.** X25519, P-256 key exchange, P-256 key generation
  and ECDSA P-256 signing run on fixed-width 32-bit words with masks instead of branches. Proved:
  the sequence of machine operations is the same for every secret. This is a model of time, not
  time itself (see [Assumptions](#assumptions-trusted-not-proved)).
- **The browser.** lbrowse never shows a truncated page as complete, never passes terminal escape
  codes from a page to the terminal, and never follows a redirect from https to http.
- **The proofs catch real bugs.** Writing the specs found 40 code defects, now fixed and covered
  by proofs. In mutation testing, 91 deliberately broken versions of the code were built: all 91
  fail to build.

## Compared with BoringSSL and OpenSSL

**Better:**
- Memory safety. The class of bugs behind Heartbleed (missing bounds check), buffer overflows and
  use-after-free cannot happen in LeanTLS's own code.
- The protocol state machine and X.509 validation are proved for all inputs. BoringSSL uses
  formally verified code (fiat-crypto) for some field arithmetic, but its protocol logic is tested
  and fuzzed, not proved.
- The specs found 40 defects in the code (missing checks, wrong alerts, EOF taken as a clean
  end, ...). All are fixed and now covered by proofs, so they cannot come back unnoticed.
- Small and reviewable: one connection interpreter, one pure decision function per step.

**Worse:**
- **Speed.** Bulk transfer is pure Lean: ChaCha20-Poly1305 runs at about 30–45 MB/s and
  AES-128-GCM at about 1.5 MB/s. Mature libraries use assembly and the CPU's AES and SIMD
  instructions and are much faster. Handshakes are slow too: measured with `tlsget` against a
  local OpenSSL server, 83 ms with X25519 and 181 ms with a P-256 HelloRetryRequest (process
  start included). A P-256 key share, shared secret or ECDSA signature takes about 50 ms each.
- **Side channels.** Lean cannot talk about time, so the constant-time guarantee is about a model.
  RSA private-key operations use GMP and are not constant-time. The compilers and the CPU are
  trusted. Key material cannot be wiped from memory.
- **Maturity.** Not audited, no large-scale fuzzing, no production use (it serves only a public
  test target, [hackme.click](https://hackme.click), through leannginx).
- **Features.** TLS 1.3 only. No session resumption, no client certificates, no revocation
  checks, no AES-256-GCM, no Ed25519 or P-384 server keys.

## Assumptions (trusted, not proved)

- **The IO shell:** the socket sends and receives the bytes given, in order; timeouts and the
  clock are correct; the operating system's random bytes are uniformly random.
- **The toolchain and machine:** the Lean compiler, the C compiler, the Lean runtime, GMP (big
  integer arithmetic) and the CPU. A few known-answer specs (`native_decide`) also trust the Lean
  compiler; none of the "for all inputs" proofs does.
- **The TLS message parsers** (ClientHello, ServerHello, Certificate message) are not specified as
  a whole; the protocol proofs are about the parsed values. The X.509, DER and PEM parsers are
  proved.
- **Our reading of the RFC.** Each requirement theorem is our formal reading of an RFC sentence.
  It is not checked against an independent formal model of TLS 1.3. Only MUST-level sentences are
  tabulated.
- **Timing:** the constant-time proofs use an operation-count model; real instruction timing,
  caches and the compiler output are not modelled.
- **The root store** comes from the system (or `$SSL_CERT_FILE`) and is trusted as given.
- **RSA keys:** the primes `p` and `q` in a server's RSA key file are assumed prime. Everything
  else about the key is checked at load time.

The complete list, with what is proved around each assumption, is in
[SRC/DOC/proofs.md](SRC/DOC/proofs.md#what-is-trusted-not-proved).

## Known problems

- No certificate revocation (CRL, OCSP).
- RSA private-key operations (server signing with an RSA key) are not constant-time.
- AES-128-GCM is slow (about 1.5 MB/s); ChaCha20-Poly1305 is preferred for that reason.
- Keys are not erased from memory; the runtime frees them without zeroing.
- The constant-time elliptic-curve code made handshakes slower (about 50 ms per P-256 operation).
- A CA with name constraints other than DNS names and IP addresses is rejected; constraints on the
  intermediates' own names are not checked.
- No Ed25519 in certificates, no RSA keys with the RSASSA-PSS key OID (rsa_pss_pss).
- No session resumption, no client certificates (the client answers a CertificateRequest with an
  empty Certificate; the server never asks), no 0-RTT data.
- Server: no P-384 or Ed25519 keys, no encrypted private-key files.
- `TLS_AES_256_GCM_SHA384` (a SHOULD in the RFC) is not implemented.
- One applicable RFC 9846 MUST (row 57: no leftover bytes in extension bodies) is proved for the
  server but only implemented for the client.
- Plain `http://` in lbrowse is not authenticated, so a truncated close-delimited body cannot be
  detected.

## Next steps

1. Use verified fast primitives through FFI (HACL\*, libcrux or fiat-crypto) for bulk encryption
   and key exchange, and keep the protocol logic in Lean.
2. Make RSA signing constant-time, or drop RSA server keys and sign with ECDSA only.
3. Revocation: OCSP stapling.
4. Session resumption (PSK).
5. `TLS_AES_256_GCM_SHA384`.
6. An external audit and a fuzzing campaign.
7. Merge this branch into `main` and make a release.
8. Smaller items: client certificates; P-384 and Ed25519 server keys and encrypted key files;
   Ed25519 and rsa_pss_pss in certificates; more name-constraint forms; the client side of row 57.

## Repository layout and specs

The repository follows the VeriApps layout. The root holds only configuration, generated files
and the licence; every Lean file is under `SRC/LEAN`, in three layers that import one way:

| Folder | Lake libraries | Contents | May import |
|---|---|---|---|
| `SRC/LEAN/CODE` | `LeanTLS`, `LeanBrowse`, programs `tlsget`, `lbrowse` | the implementation: everything in the binaries | CODE |
| `SRC/LEAN/SPECS` | `LeanTLSSpec` | what is promised: `SPECS_FOR_HUMANS` (primary specs, one folder per category), `SECONDARY_SPECS`, and the definitions needed to state them (the RFC/FIPS reference models, the connection model) | CODE, SPECS |
| `SRC/LEAN/PROOFS` | `LeanTLSProofs`, `LeanTLSMath` | the proofs: the requirement theorems T1-T105, the lemmas they use, the known-answer tests, and one proof per spec | anything |

`LeanTLSMath` uses Mathlib and is proof-only: no CODE module imports it, so the binaries never
link Mathlib. The tools: `SRC/TOOLS/specs_csv.py` generates [specs.csv](specs.csv), the list of
primary specs shown on veriapps.org (`--check` fails if it is stale);
`SRC/TOOLS/make_challenge.py` generates the VeriApps Challenge in `SRC/LEAN/SPEC`, the same specs as
claims for Lean's Comparator, and the Lake project `SRC/LEAN/lakefile.toml` it is checked in;
`SRC/TOOLS/check_layers.py` checks the one-way imports; `SRC/TEST/run.sh` runs all three (with
`--lean`, also the build and the axiom audit `SRC/packaging/check_axioms.py`).
[veriapps-build.toml](veriapps-build.toml) says how VeriLib builds a release, offline.

Each primary spec is a `def … : Prop` with a `/--PRIMARY SPEC` plain-language docstring, in
`SRC/LEAN/SPECS/LeanTLSSpec/SPECS_FOR_HUMANS/<category>/<topic>.lean`; its proof, of the same
name, is in `SRC/LEAN/PROOFS/LeanTLSProofs/`. A primary spec is the conjunction of secondary
specs, and each secondary spec is the statement of one requirement theorem, word for word. The
38 primary specs: 17 Privacy & Security, 5 Stability, 16 Correctness. Every requirement theorem
T1-T105 is part of one, except T80 (the elliptic-curve group law, stated with Mathlib's
Weierstrass curves), which the signing proofs use.

What is verified and what is not:

```
  verified (Lean proofs)                         trusted (not proved)
  ------------------------------------------     --------------------------------------------
  TLS 1.3 handshake, both sides (T12-T48)        socket, clock, OS random bytes (IO shell)
  record layer, alerts, KeyUpdate (T1-T9, T96)   Lean compiler, C compiler, runtime, GMP, CPU
  connection engine, whole runs (T28-T34, T69)   instruction timing, caches (CT is a model)
  X.509 / DER / PEM parsing and path building    the root store from the system
  SHA-2, HMAC/HKDF, AES-GCM, ChaCha20-Poly1305,  RSA key files: p and q prime (T83)
  X25519, P-256/384/521, RSA (equal to specs)    the TLS message parsers as a whole
  operation sequence independent of secrets      our reading of the RFC sentences
  P-521 group order prime (kernel-checked)       memory holding old keys is not wiped
```

## More documentation

- [SRC/DOC/proofs.md](SRC/DOC/proofs.md): module map, every proved statement with its theorem name,
  the full trusted list, side-channel notes and measurements, remote proof checking.
- [SRC/DOC/rfc9846-coverage.md](SRC/DOC/rfc9846-coverage.md): RFC 9846 counts, new and changed
  sentences, the 40 defects found, mutation testing.
- [SRC/DOC/rfc9846-musts.csv](SRC/DOC/rfc9846-musts.csv): every RFC 9846 MUST sentence and the theorems
  that cover it.
- [SRC/DOC/requirements-index.md](SRC/DOC/requirements-index.md): index of the requirement theorems.
- [leannginx](https://github.com/Beneficial-AI-Foundation/leannginx): an nginx-like web server
  that uses LeanTLS for HTTPS.

## License

MIT, see [LICENSE](LICENSE).
