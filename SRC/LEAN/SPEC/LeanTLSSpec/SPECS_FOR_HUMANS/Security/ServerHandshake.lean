import CODE.LeanTLS
import CODE.LeanBrowse
/-!
# Security: Server handshake

What the TLS server agrees to when a client connects, and which certificate/key pairs it accepts.
-/

namespace LeanTLSSpec

open LeanTLS LeanTLS.TLS13 in
/--PRIMARY SPEC
When the server accepts a connection, the client offered TLS 1.3, the ChaCha20-Poly1305 cipher and
the signature method of the server's certificate, and the key the server uses is one the client
sent, of the right size: a 32-byte X25519 key or a 65-byte P-256 point.
-/
def negotiate_accept : Prop :=
  ∀ (ch : ClientHello) (scheme g : Nat) (k : ByteArray) (sc : Nat) (alpn : Bool) (h : negotiate ch scheme = .accept g k sc alpn),
    0x0304 ∈ ch.versions ∧ TLS_CHACHA20_POLY1305_SHA256 ∈ ch.suites ∧ scheme ∈ ch.sigAlgs ∧
    sc = scheme ∧ (g, k) ∈ ch.shares ∧
    ((g = GROUP_X25519 ∧ k.size = 32) ∨ (g = GROUP_SECP256R1 ∧ k.size = 65))

open LeanTLS LeanTLS.TLS13 in
/--PRIMARY SPEC
A client that does not offer TLS 1.3 is refused with the "protocol version" alert: the server never
falls back to an older TLS version.
-/
def negotiate_tls13_only : Prop :=
  ∀ (ch : ClientHello) (scheme : Nat) (h : 0x0304 ∉ ch.versions),
    ∃ c, negotiate ch scheme = .alert c ∧ c = 70

open LeanTLS LeanTLS.TLS13 in
/--PRIMARY SPEC
When the server loads a certificate file and a private key file successfully, the first certificate
can be read and the private key belongs to it. A key that does not match its certificate is never
loaded.
-/
def identity_ofPem_matches : Prop :=
  ∀ (certPem keyPem : String) (i : Server.Identity) (h : Server.Identity.ofPem certPem keyPem = .ok i),
    ∃ der leaf, i.chain.head? = some der ∧ X509.parse der = .ok leaf ∧
      i.key.matches leaf.key = true

end LeanTLSSpec
