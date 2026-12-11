# Proposed README text: X.509 (branch fix/x509)

Replace the matching parts of `README.md` with the text below.

## Feature table row (was "chain to system roots, validity, CA constraints, hostname (RFC 6125), CertificateVerify")

| X.509 path validation | `X509.lean` | chain to system roots; validity dates; issuers must be CAs with keyCertSign (where keyUsage is present) and respect pathLenConstraint (RFC 5280 §4.2.1.9); unknown critical extensions rejected; hostname (RFC 6125); at most 8 extra certificates and `9·(8+R)` signature checks per chain; CertificateVerify |

## "What's proved" bullet (replaces the `matchLabels_wild_one` bullet)

- `X509.validate_sound` (`LeanTLS/Spec/X509Props.lean`): every chain `validate` accepts is a
  `ValidPath`. The leaf is the first certificate sent; it is inside its validity period, has no
  unknown critical extension, names the host and allows serverAuth. Above it is a path of at most
  8 certificates the server sent, each one signed by the next one's key with matching names. Every
  issuer is a CA (`cA=TRUE`, `keyCertSign` if `keyUsage` is present), inside its validity
  period, without unknown critical extensions, and with `pathLenConstraint` at least the number
  of intermediates below it. The top certificate is a trusted root or is signed by a trusted
  root's key. Signature verification itself is used as a black box.
- `X509.validate_pathLen`, `pathLen_at`, `pathLenOk_iff`: the CA at position `k` of an accepted
  path (k intermediates below it) has `pathLen ≥ k`, as RFC 5280 requires.
- `X509.hostMatches_iff`: the exact hostname rule. A certificate name matches a host iff, after
  ASCII lowercasing and dropping one trailing dot, either the name has no `*` or empty label and
  equals the host, or the name is `*.rest` with `rest` having at least two labels (none `*` or
  empty) and the host is one non-empty label, then `.`, then `rest`. No IP-address or IDN rules:
  an IP host is compared like a DNS name.
- `X509.matchLabels_wild_suffix`, `matchLabels_wild_one`, `matchLabels_wild_not_parent`,
  `matchLabels_wild_tld`: a wildcard stands for exactly one non-empty label, the other labels
  must be the pattern's, it never matches the bare parent domain, and `*.com` matches nothing.
- `X509.validate_sigChecks`: whatever the server sends, path building does at most
  `9 · (8 + R)` signature checks for `R` trusted roots (it looks at no more than 8 certificates
  after the leaf, checks each (certificate, issuer) pair once, and searches breadth-first without
  revisiting a certificate).

## "Specs" bullet for `LeanTLS/Spec/X509.lean` (replaces the current one)

- `LeanTLS/Spec/X509.lean`:
  - example.com's real chain validates at a fixed date. It fails for a wrong host, for a wildcard
    used across two labels, after expiry, without roots, and with one flipped signature bit.
  - Chains made with OpenSSL: Root → A(pathLen 0) → B(CA) → leaf is rejected and
    Root → A(pathLen 0) → leaf accepted, in any order and with extra certificates; an issuer
    without the CA bit, an expired intermediate, and a root impostor (right name, other key) are
    rejected; eight mutually issuing CA certificates are rejected quickly.
  - RFC 8448's CertificateVerify verifies.
  - RFC 6125 hostname cases (including `*.example.com` vs `www.google.com`) and P-256 key
    agreement.

## Changelog line

- X.509: fixed pathLenConstraint off-by-one (a pathLen-0 CA could have a sub-CA below it).
  Path building is now breadth-first over at most 8 certificates with every signature checked
  once (a server could previously make the client search about n^7 paths). Wildcard names
  with an empty label after `*` are rejected.
