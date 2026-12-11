import Std.Async
import LeanTLS.Client
import LeanTLS.ServerMessages
/-!
# TLS 1.3 server connection

The server handshake `serverAccept` is a program of the connection engine (`Prog`, `Client.lean`)
over the pure server side (`ServerMessages`, `Sign`, `KeySchedule`, `Record`) and the shared
decisions in `Client.lean` (`Dir.seal`, `Dir.open`, `readStep`, `postHandshake`, `checkFinished`,
`x25519Shared`); after it, `readOp`, `writeOp`, `closeOp`, `keyUpdateOp` are the same programs the
client runs. `accept` and `Conn.*` run them (`Prog.interp`) over a caller-supplied `Transport`, so
the caller keeps control of sockets and timeouts. `LeanTLS/Spec/IOModel.lean` proves properties
of whole connections of these programs (T28–T34).

Handshake: ClientHello → [HelloRetryRequest, (CCS) → ClientHello] → ServerHello, (CCS),
{EncryptedExtensions, Certificate, CertificateVerify, Finished} → client {Finished}, which is
checked. Then application data in both directions, KeyUpdate, close_notify. Alerts: plaintext
only before the ServerHello is sent; after it, sealed under the server's handshake key, and after
the handshake under its application key (`alertRecord`, T7). Unsupported: resumption, 0-RTT
(offered early data is skipped, §4.2.10), client certificates (the server never asks for them).
-/
namespace LeanTLS.Server
open Std.Async TLS13 Record

/-- A byte stream the TLS layer runs over. `recv ms`: `none` = timed out, `some none` = closed. -/
structure Transport where
  recv : Nat → Async (Option (Option ByteArray))
  send : ByteArray → Async Unit

/-- A certificate chain (DER, leaf first) and its private key. -/
structure Identity where
  chain : List ByteArray
  key : Sign.PrivKey

/-- Load an identity from PEM files' contents; checks that the key matches the leaf. -/
def Identity.ofPem (certPem keyPem : String) : Except String Identity :=
  let chain := X509.pemCerts certPem
  match chain.head? with
  | none => .error "no certificate found in PEM"
  | some leafDer =>
    match X509.parse leafDer with
    | .error e => .error e
    | .ok leaf =>
      match Sign.parsePrivateKeyPem keyPem with
      | .error e => .error e
      | .ok key =>
        if key.matches leaf.key then .ok { chain, key }
        else .error "private key does not match the certificate"

/-- §4, §5.1: the first handshake message must be a ClientHello (1) that ends its record (it
precedes a key change); otherwise `unexpected_message` (10). `accept` calls this on the first
ClientHello and on the second one after a HelloRetryRequest. -/
def checkFirstMessage (ty : Nat) (rest : ByteArray) : Option Nat :=
  if ty ≠ 1 then some 10 else if rest.size ≠ 0 then some 10 else none

/-- §4, §4.4.4, §5.1: after its flight the server accepts only the client Finished
(`checkFinished`, mismatch → `decrypt_error`), which must end its record; any other handshake
message is `unexpected_message` (10). `accept` calls this on the next handshake message. -/
def checkClientFinished (clientHs transcript : ByteArray) (ty : Nat) (body rest : ByteArray) :
    Option Nat :=
  if ty ≠ 20 then some 10
  else match checkFinished clientHs transcript body with
    | some a => some a
    | none => if rest.size ≠ 0 then some 10 else none

/-- How many bytes of records that fail to decrypt the server skips while waiting for the client
Finished, when the client offered early data it does not accept (§4.2.10: "skips past early data
by attempting to deprotect received records using the handshake traffic key, discarding records
which fail deprotection (up to the configured max_early_data_size)"). -/
def maxEarlySkip : Nat := 65536

/-- §4.2.10: skip a record that failed deprotection with `bad_record_mac` only when the client
offered `early_data` and the bytes skipped so far plus this record stay within `maxEarlySkip`;
returns the new count. Every other failure is fatal. `accept` calls this on every record of the
client's second flight that `Dir.open` refuses. -/
def skipEarly (offered : Bool) (skipped len err : Nat) : Option Nat :=
  if offered && err == 20 && skipped + len ≤ maxEarlySkip then some (skipped + len) else none

/-! ## The server handshake (engine program) -/

open Eng

/-- How a server handshake ends. -/
inductive AcceptResult where
  /-- handshake complete, application keys installed -/
  | tls (serverName : Option String) (alpn : Bool)
  /-- the peer did not speak TLS; these are the bytes it sent -/
  | plain (firstBytes : ByteArray)
  | failed (reason : String)

/-- Fail the handshake (`markFailed`: the alert, if any, is plaintext before the ServerHello was
sent and sealed under the server handshake key after it). -/
def sFail (alert : Option Nat) (msg : String) : Prog AcceptResult := do
  markFailed alert
  pure (.failed msg)

/-- Read one complete plaintext handshake message (a ClientHello) from records, through at most
`rounds` records. Before the first ClientHello no change_cipher_spec is allowed; before the second
one (after a HelloRetryRequest) one is dropped when `checkHsCCS` allows it. -/
def readClientHello (ms : Nat) (allowCCS : Bool) :
    Nat → ByteArray → Prog (Except (Option Nat × String) (Nat × ByteArray × ByteArray))
  | rounds, hs =>
    match parseHs hs with
    | some m => pure (.ok m)
    | none =>
      match rounds with
      | 0 => pure (.error (some 50, "ClientHello too large"))
      | r + 1 => do
        match ← readRecord ms recvFuel with
        | .tooLong a => pure (.error (some a, "record too long"))
        | .record 22 _ b =>
          match checkPlainFragment 22 b with
          | some a => pure (.error (some a, "empty handshake record"))
          | none => readClientHello ms allowCCS r (hs ++ b)
        | .record 20 _ b =>
          if !allowCCS then pure (.error (some 10, "change_cipher_spec before the ClientHello"))
          else match checkHsCCS (hs.size != 0) b with
            | some a => pure (.error (some a, "bad or misplaced change_cipher_spec"))
            | none => readClientHello ms allowCCS r hs
        | .record 21 _ b => pure (.error (none, s!"client alert: {alertName (rd8 b 1)}"))
        | .record ty _ _ => pure (.error (some 10, s!"record type {ty} before the ClientHello"))
        | _ => pure (.error (none, "connection closed before ClientHello"))

/-- Read a ClientHello that must be the first message and end its record (`checkFirstMessage`)
and parse it. -/
def readFirstHello (ms : Nat) (allowCCS : Bool) :
    Prog (Except (Option Nat × String) (ByteArray × ClientHello)) := do
  match ← readClientHello ms allowCCS 64 .empty with
  | .error e => pure (.error e)
  | .ok (ty, chBody, rest) =>
    match checkFirstMessage ty rest with
    | some a => pure (.error (some a, "expected a ClientHello that ends its record"))
    | none =>
      match Parser.run parseClientHello chBody with
      | .ok ch => pure (.ok (chBody, ch))
      | .error e => pure (.error (some 50, s!"bad ClientHello: {e}"))

/-- Wait for the client Finished (`checkClientFinished`) through at most `fuel` steps; records
are opened with the stored receiving direction (the client handshake key). Undecryptable early
data is skipped (`skipEarly`, §4.2.10). `none`: the Finished is correct. -/
def finishedLoop (clientHs transcript : ByteArray) (earlyOffered : Bool) (ms : Nat) :
    Nat → ByteArray → Nat → Prog (Option (Option Nat × String))
  | 0, _, _ => pure (some (some 10, "no client Finished"))
  | fuel + 1, cbuf, skipped =>
    match parseHs cbuf with
    | some (ty, body, rest) =>
      match checkClientFinished clientHs transcript ty body rest with
      | some a => pure (some (some a, s!"client Finished rejected (alert {a})"))
      | none => pure none
    | none => do
      match ← readRecord ms recvFuel with
      | .tooLong a => pure (some (some a, "record too long"))
      | .record 20 _ b =>
        match checkHsCCS (cbuf.size != 0) b with
        | some a => pure (some (some a, "bad or misplaced change_cipher_spec"))
        | none => finishedLoop clientHs transcript earlyOffered ms fuel cbuf skipped
      | .record 21 _ b => pure (some (none, s!"client alert: {alertName (rd8 b 1)}"))
      | .record 23 hdr body => do
        let s ← getSt
        match s.rd.open hdr body with
        | .error a =>
          match skipEarly earlyOffered skipped body.size a with
          | some n => finishedLoop clientHs transcript earlyOffered ms fuel cbuf n
          | none => pure (some (some a, s!"{alertName a} in handshake"))
        | .ok ((content, ity), rd') => do
          setSt { s with rd := rd' }
          if ity = 22 then finishedLoop clientHs transcript earlyOffered ms fuel (cbuf ++ content) skipped
          else if ity = 21 then pure (some (none, s!"client alert: {alertName (rd8 content 1)}"))
          else pure (some (some 10, "unexpected record during handshake"))
      | .record ty _ _ => pure (some (some 10, s!"record type {ty} during handshake"))
      | _ => pure (some (none, "connection closed during handshake"))

/-- After the key exchange: ServerHello (random: 32 fresh bytes), the compatibility CCS unless
already sent, and the encrypted flight sealed under the server handshake key, in one send; then
the client Finished; then the application keys. -/
def serverFinish (ident : Identity) (ms : Nat) (ch : ClientHello) (pre : ByteArray) (ccsSent : Bool)
    (group : Nat) (pub shared : ByteArray) (alpn : Bool) : Prog AcceptResult := do
  let srvRandom ← draw 32
  let sh := serverHello srvRandom ch.sessionId group pub
  let secrets := handshakeSecrets shared (pre ++ sh)
  let salt ← draw 32
  match serverFlight secrets (pre ++ sh) ident.chain ident.key alpn salt with
  | none => sFail (some 80) "signing failed"
  | some (flight, transcript) =>
    match plainRecord 22 0x0303 sh, Dir.sendStep 22 flight (Dir.ofSecret secrets.serverHs) with
    | some rec, (some sealed, d') => do
      modifySt fun s => { s with wr := some d', rd := Dir.ofSecret secrets.clientHs }
      emit (rec ++ (if ccsSent then .empty else ccsRecord) ++ sealed)
      match ← finishedLoop secrets.clientHs transcript (ch.extTypes.contains 42) ms 256 .empty 0 with
      | some (a, msg) => sFail a msg
      | none => do
        modifySt fun s => { s with rd := Dir.ofSecret (appSecrets secrets.master transcript).1,
                                   wr := some (Dir.ofSecret (appSecrets secrets.master transcript).2) }
        pure (.tls ch.serverName alpn)
    | _, _ => sFail (some 80) "sealing failed"

/-- The ephemeral key exchange for the negotiated group (32 fresh private random bytes,
`keyShare`), then `serverFinish`. -/
def serverKeys (ident : Identity) (ms : Nat) (ch : ClientHello) (pre : ByteArray) (ccsSent : Bool)
    (group : Nat) (peer : ByteArray) (alpn : Bool) : Prog AcceptResult := do
  let priv ← draw 32
  match (keyShare group priv).2 peer with
  | none => sFail (some 47) "invalid key share"
  | some shared => serverFinish ident ms ch pre ccsSent group (keyShare group priv).1 shared alpn

/-- After a HelloRetryRequest for group `g` (`serverChoice` = `retry`): send it with the
compatibility CCS (Appendix D.4), read the second ClientHello and decide with `serverChoice2`;
§4.4.1: ClientHello1 is replaced by its message_hash in the transcript. -/
def serverRetry (ident : Identity) (ms : Nat) (chBody1 : ByteArray) (ch1 : ClientHello) (g : Nat) :
    Prog AcceptResult :=
  match plainRecord 22 0x0303 (helloRetryRequest ch1.sessionId g) with
  | none => sFail (some 80) "HelloRetryRequest too long"
  | some rec => do
    emit (rec ++ ccsRecord)
    match ← readFirstHello ms true with
    | .error (a, msg) => sFail a msg
    | .ok (chBody2, ch2) =>
      match serverChoice2 ch2 g ident.key.scheme with
      | .accept group peer _ alpn =>
        serverKeys ident ms ch2 (messageHash (hsMsg 1 chBody1) ++ helloRetryRequest ch1.sessionId g ++ hsMsg 1 chBody2) true group peer alpn
      | .alert code => sFail (some code) s!"second ClientHello refused (alert {code})"
      | .retry _ => sFail (some 47) "second ClientHello refused"

/-- **The server handshake.** A fresh state; the first bytes decide TLS (a handshake record,
0x16) or not; then the ClientHello, the identity for its SNI name (`pick`), the negotiation
(`serverChoice`, at most one HelloRetryRequest), the key exchange and the flight. `ms` is the
wait for each receive. -/
def serverAccept (pick : Option String → Option Identity) (ms : Nat) : Prog AcceptResult := do
  setSt {}
  match ← recvBytes ms with
  | some (some first) =>
    if first.size = 0 then pure (.failed "no data")
    else if byteAt first 0 ≠ 22 then pure (.plain first)
    else do
      modifySt fun s => { s with rbuf := first }
      match ← readFirstHello ms false with
      | .error (a, msg) => sFail a msg
      | .ok (chBody1, ch1) =>
        match pick ch1.serverName with
        | none => sFail (some 112) "no certificate for this name"
        | some ident =>
          match serverChoice ch1 ident.key.scheme with
          | .alert code => sFail (some code) s!"negotiation failed (alert {code})"
          | .accept group peer _ alpn => serverKeys ident ms ch1 (hsMsg 1 chBody1) false group peer alpn
          | .retry g => serverRetry ident ms chBody1 ch1 g
  | _ => pure (.failed "no data")

/-! ## IO shell -/

structure Conn where
  t : Transport
  /-- the connection state the engine reads and writes -/
  st : IO.Ref St
  /-- SNI host name the client asked for. -/
  serverName : Option String
  alpn : Bool

inductive Accepted where
  | tls (c : Conn)
  /-- The peer did not speak TLS; these are the bytes it sent (e.g. a plain HTTP request). -/
  | plain (firstBytes : ByteArray)
  | failed (reason : String)

/-- The server's effects: the caller's transport, the state reference, the OS random generator
(`IO.getRandomBytes`), the system clock. -/
def transportEffects (t : Transport) (st : IO.Ref St) : Effects Async where
  send := t.send
  trySend b := try t.send b catch _ => pure ()
  recv := t.recv
  random n := IO.getRandomBytes n.toUSize
  now := unixNow
  get := st.get
  set := st.set
  fail msg := throw <| IO.userError msg

/-- Run the server handshake (`serverAccept`). `pick` chooses the identity for the SNI name (or
the default). `ms` is the timeout for each read. -/
def accept (t : Transport) (pick : Option String → Option Identity) (ms : Nat) : Async Accepted := do
  let st ← IO.mkRef ({} : St)
  match ← (serverAccept pick ms).interp (transportEffects t st) with
  | .tls serverName alpn => return .tls { t, st, serverName, alpn }
  | .plain b => return .plain b
  | .failed r => return .failed r

namespace Conn

def effects (c : Conn) : Effects Async := transportEffects c.t c.st

/-- Send application data (`writeOp`). -/
def write (c : Conn) (data : ByteArray) : Async Unit := (writeOp data).interp c.effects

/-- Next chunk of application data (`readOp`): `none` = timed out, `some none` = the peer sent
close_notify.

**Contract** (same as the client's `Conn.read`): `some none` is returned ONLY after a real
close_notify (`Requirements.T33_read_eod`). Every other end of the stream throws: transport EOF
without close_notify (`truncationError`), bad record MAC, a received alert other than
close_notify, a too-long record (refused from its header alone), or any other fatal error; for an
error it detected itself it first sends the alert, sealed. After a throw, `write` and `close` send
nothing more. -/
def read (c : Conn) (ms : Nat) : Async (Option (Option ByteArray)) := do
  match ← (readOp false ms).interp c.effects with
  | .data d => return some (some d)
  | .eod => return some none
  | .timeout => return none

/-- Send a KeyUpdate (`keyUpdateOp`). -/
def keyUpdate (c : Conn) (requestPeer : Bool := false) : Async Unit :=
  (keyUpdateOp requestPeer).interp c.effects

/-- Send close_notify unless the connection failed (`closeOp`). -/
def close (c : Conn) : Async Unit := closeOp.interp c.effects

end Conn
end LeanTLS.Server
