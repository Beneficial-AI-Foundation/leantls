import CODE.LeanTLS
import CODE.LeanBrowse
import SPEC.LeanTLSSpec.Data.Server
/-!
# Correctness: Handshake messages

The client and the server understand each other's handshake messages.
-/

namespace LeanTLSSpec

open LeanTLS LeanTLS.TLS13 LeanTLS.Spec in
/--PRIMARY SPEC
In a worked example, the server reads the client's opening message (ClientHello) and finds TLS 1.3,
ChaCha20-Poly1305, the X25519 key, both key-exchange groups, HTTP/1.1 and the session id; and the
client reads the server's reply (ServerHello) and finds TLS 1.3, ChaCha20-Poly1305 and the server's
key.
-/
def handshake_messages_roundtrip : Prop :=
  ((Parser.run parseClientHello (clientHelloBody tRandom tSid (GROUP_X25519, tPub) "a.b")).toOption.map
      (fun ch => (ch.versions, ch.suites, ch.shares.map (·.1), ch.groups, ch.alpn == [http11],
                  ch.sessionId == tSid)) =
    some ([0x0304], [TLS_CHACHA20_POLY1305_SHA256], [GROUP_X25519],
          [GROUP_X25519, GROUP_SECP256R1], true, true)) ∧
  ((Parser.run parseServerHello (serverHelloBody tRandom tSid GROUP_X25519 tPub)).toOption.map
      (fun sh => (sh.version, sh.cipherSuite, sh.keyShareGroup, sh.keyShare == tPub, sh.isHRR)) =
    some (0x0304, TLS_CHACHA20_POLY1305_SHA256, GROUP_X25519, true, false))

end LeanTLSSpec
