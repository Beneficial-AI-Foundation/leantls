import Std.Async
import LeanTLS.Client
import LeanTLS.ServerMessages
import LeanTLS.ServerIdentity
/-!
# TLS 1.3 server connection (IO)

An `Async` shell around the pure server side (`ServerMessages`, `Sign`, `KeySchedule`,
`Record`) and the pure record functions in `Client.lean` (`Dir.seal`, `Dir.open`, `readStep`,
`postHandshake`, `checkFinished`, `x25519Shared`): it reads and writes records over a
caller-supplied `Transport`, so the caller keeps control of sockets and timeouts. The protocol
decisions are those pure functions (see `LeanTLS/Requirements.lean`); this IO code is not verified.

Handshake: ClientHello → [HelloRetryRequest, (CCS) → ClientHello] → ServerHello, (CCS),
{EncryptedExtensions, Certificate, CertificateVerify, Finished} → client {Finished}, which is
checked. Then application data in both directions, KeyUpdate, close_notify. Alerts: plaintext
only before the ServerHello is sent; after it, sealed under the server's handshake key, and after
the handshake under its application key (`alertRecord`, T7). Unsupported: resumption, 0-RTT
(offered early data is skipped, §4.2.10), client certificates (the server never asks for them).

Certificates: `acceptWith` takes every identity the application offers for the SNI name and
chooses one with `serverDecide` (`selectIdentity`: key scheme and keyUsage, chain signature
algorithms against signature_algorithms_cert / signature_algorithms, SHA-1 only as a last
resort the client permits; §4.2.3, §4.4.2.2). `accept` is `acceptWith` with one identity.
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

structure Conn where
  t : Transport
  rbuf : IO.Ref ByteArray
  hsbuf : IO.Ref ByteArray
  rd : IO.Ref Dir
  wr : IO.Ref Dir
  closed : IO.Ref Bool
  /-- A fatal error happened: nothing more is sent (§6). -/
  failed : IO.Ref Bool
  /-- SNI host name the client asked for. -/
  serverName : Option String
  alpn : Bool

inductive Accepted where
  | tls (c : Conn)
  /-- The peer did not speak TLS; these are the bytes it sent (e.g. a plain HTTP request). -/
  | plain (firstBytes : ByteArray)
  | failed (reason : String)

def record (ty : Nat) (body : ByteArray) : ByteArray := u8 ty ++ be16 0x0303 ++ be16 body.size ++ body

/-- The first byte the client sent starts a TLS handshake record (content type 22). Anything
else, an SSL 2.0 CLIENT-HELLO included (its first byte has the high bit set), is not TLS
(Appendix D.5) and `acceptWith` returns it as `.plain`. -/
def isHandshakeStart (first : ByteArray) : Bool := byteAt first 0 == 22

/-- What the server sends when it answers with a HelloRetryRequest: the HelloRetryRequest
record, then the compatibility change_cipher_spec (Appendix D.4: after its first handshake
message). -/
def hrrSend (hrr : ByteArray) : ByteArray := record 22 hrr ++ compatCCS

/-- What the server sends after deciding to accept: the ServerHello record, the compatibility
change_cipher_spec unless it already followed a HelloRetryRequest (Appendix D.4), then the
protected flight. -/
def shSend (ccsSent : Bool) (sh sealed : ByteArray) : ByteArray :=
  record 22 sh ++ (if ccsSent then ByteArray.empty else compatCCS) ++ sealed

/-- Send alert `a` under `prot` (`alertRecord`: plaintext only when `prot = none`, i.e. before the
    ServerHello was sent), best effort. -/
def sendAlert (t : Transport) (prot : Option Dir) (a : Nat) : Async Unit := do
  if let some (r, _) := alertRecord prot a then
    try t.send r catch _ => pure ()

/-- One raw record `(type, header, body)`; `.ok none` on close or timeout; `.error a` for a
    header `checkRecordLen` refuses (`record_overflow`), as soon as its 5 bytes are in. -/
partial def readRecord (t : Transport) (rbuf : IO.Ref ByteArray) (ms : Nat) :
    Async (Except Nat (Option (Nat × ByteArray × ByteArray))) := do
  let buf ← rbuf.get
  if buf.size ≥ 5 then
    let len := rd16 buf 3
    if let some a := checkRecordLen (rd8 buf 0) len then return .error a
    if buf.size ≥ 5 + len then
      rbuf.set (buf.extract (5 + len) buf.size)
      return .ok (some (rd8 buf 0, buf.extract 0 5, buf.extract 5 (5 + len)))
  match ← t.recv ms with
  | some (some d) =>
    if d.size == 0 then return .ok none
    rbuf.modify (· ++ d)
    readRecord t rbuf ms
  | _ => return .ok none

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

/-- Read one complete plaintext handshake message (a ClientHello) from records. Before the
    first ClientHello no change_cipher_spec is allowed; before the second one (after a
    HelloRetryRequest) one is dropped when `checkHsCCS` allows it. -/
partial def readClientHello (t : Transport) (rbuf : IO.Ref ByteArray) (ms : Nat) (allowCCS : Bool)
    (hs : ByteArray) (rounds : Nat) : Async (Except (Option Nat × String) (Nat × ByteArray × ByteArray)) := do
  match parseHs hs with
  | some m => return .ok m
  | none =>
    if rounds == 0 then return .error (some 50, "ClientHello too large")
    match ← readRecord t rbuf ms with
    | .error a => return .error (some a, "record too long")
    | .ok (some (22, _, b)) =>
      if let some a := checkPlainFragment 22 b then return .error (some a, "empty handshake record")
      readClientHello t rbuf ms allowCCS (hs ++ b) (rounds - 1)
    | .ok (some (20, _, b)) =>
      if !allowCCS then return .error (some 10, "change_cipher_spec before the ClientHello")
      if let some a := checkHsCCS (hs.size != 0) b then
        return .error (some a, "bad or misplaced change_cipher_spec")
      readClientHello t rbuf ms allowCCS hs (rounds - 1)
    | .ok (some (21, _, b)) => return .error (none, s!"client alert: {alertName (rd8 b 1)}")
    | .ok (some (ty, _, _)) => return .error (some 10, s!"record type {ty} before the ClientHello")
    | .ok none => return .error (none, "connection closed before ClientHello")

/-- Run the server handshake. `pickAll` lists the identities for the SNI name (or the default);
`serverDecide` chooses among them. `ms` is the timeout for each read. -/
def acceptWith (t : Transport) (pickAll : Option String → List Identity) (ms : Nat) :
    Async Accepted := do
  let rbuf ← IO.mkRef ByteArray.empty
  -- First bytes: a TLS handshake record starts with 0x16.
  let first ← match ← t.recv ms with
    | some (some d) => pure d
    | _ => return .failed "no data"
  if first.size == 0 then return .failed "no data"
  if !isHandshakeStart first then return .plain first
  rbuf.set first
  -- Before the ServerHello the server has no keys: its alerts are plaintext (`prot = none`).
  let failPlain (a : Option Nat) (msg : String) : Async Accepted := do
    if let some a := a then sendAlert t none a
    return .failed msg
  -- ClientHello (it may span several records)
  let (ty1, chBody1, rest1) ← match ← readClientHello t rbuf ms false .empty 64 with
    | .ok m => pure m
    | .error (a, msg) => return ← failPlain a msg
  if let some a := checkFirstMessage ty1 rest1 then
    return ← failPlain (some a) "expected a ClientHello that ends its record"
  let ch1 ← match Parser.run parseClientHello chBody1 with
    | .ok ch => pure ch
    | .error e => return ← failPlain (some 50) s!"bad ClientHello: {e}"
  let idents := pickAll ch1.serverName
  if idents.isEmpty then return ← failPlain (some 112) "no certificate for this name"
  -- §4.2.3, §4.4.2.2: the identities that could be used, with what the choice needs to know
  let cands := idents.filterMap fun i => (idInfoOf i.key.scheme i.chain).map (i, ·)
  -- Choose the identity and negotiate, with at most one HelloRetryRequest (§4.1.1, §4.1.4)
  let (ident, ch, pre, ccsSent, group, peer, alpn) ← match serverDecide ch1 cands with
    | (_, .alert code) => return ← failPlain (some code) s!"negotiation failed (alert {code})"
    | (none, _) => return ← failPlain (some 80) "no identity chosen"
    | (some (ident, _), .accept group peer _ alpn) =>
      pure (ident, ch1, hsMsg 1 chBody1, false, group, peer, alpn)
    | (some (ident, _), .retry g) =>
      let hrr := helloRetryRequest ch1.sessionId g
      -- the compatibility CCS follows the server's first handshake message (Appendix D.4)
      t.send (hrrSend hrr)
      let (ty2, chBody2, rest2) ← match ← readClientHello t rbuf ms true .empty 64 with
        | .ok m => pure m
        | .error (a, msg) => return ← failPlain a msg
      if let some a := checkFirstMessage ty2 rest2 then
        return ← failPlain (some a) "expected a second ClientHello that ends its record"
      let ch2 ← match Parser.run parseClientHello chBody2 with
        | .ok ch => pure ch
        | .error e => return ← failPlain (some 50) s!"bad second ClientHello: {e}"
      if let some a := checkSecondHello ch1 ch2 then
        return ← failPlain (some a) "second ClientHello changed server_name or signature algorithms"
      match serverChoice2 ch2 g ident.key.scheme with
      | .accept group peer _ alpn =>
        -- §4.4.1: ClientHello1 is replaced by its message_hash in the transcript
        pure (ident, ch2, messageHash (hsMsg 1 chBody1) ++ hrr ++ hsMsg 1 chBody2, true, group,
          peer, alpn)
      | .alert code => return ← failPlain (some code) s!"second ClientHello refused (alert {code})"
      | .retry _ => return ← failPlain (some 47) "second ClientHello refused"
  -- Ephemeral key exchange
  let rnd ← IO.getRandomBytes 32
  let (pub, shared?) :=
    if group == GROUP_X25519 then
      (X25519.publicKey rnd, x25519Shared rnd peer)
    else
      let (d, p) := EC.p256Keygen rnd
      (p, EC.p256Shared d peer)
  let some shared := shared? | return ← failPlain (some 47) "invalid key share"
  let srvRandom ← IO.getRandomBytes 32
  let sh := serverHello srvRandom ch.sessionId group pub
  let transcript := pre ++ sh
  let secrets := handshakeSecrets shared transcript
  let salt ← IO.getRandomBytes 32
  let some (flight, transcript) := serverFlight secrets transcript ident.chain ident.key alpn salt
    | return ← failPlain (some 80) "signing failed"
  let some (sealed, sHs) := (Dir.ofSecret secrets.serverHs).sealAll 22 flight
    | return ← failPlain (some 80) "sealing failed"
  t.send (shSend ccsSent sh sealed)
  -- From here on alerts are sealed under the server handshake key (after the flight's records).
  let fail (a : Option Nat) (msg : String) : Async Accepted := do
    if let some a := a then sendAlert t (some sHs) a
    return .failed msg
  -- Client Finished (`checkFinished`); it must end its record (§5.1)
  let earlyOffered := ch.extTypes.contains 42
  let mut cbuf := ByteArray.empty
  let mut rd := Dir.ofSecret secrets.clientHs
  let mut finished := false
  let mut skipped := 0
  for _ in [0:256] do
    if finished then break
    match parseHs cbuf with
    | some (ty, body, rest) =>
      if let some a := checkClientFinished secrets.clientHs transcript ty body rest then
        return ← fail (some a) s!"client Finished rejected (alert {a})"
      finished := true
    | none =>
      match ← readRecord t rbuf ms with
      | .error a => return ← fail (some a) "record too long"
      | .ok (some (20, _, b)) =>
        if let some a := checkHsCCS (cbuf.size != 0) b then
          return ← fail (some a) "bad or misplaced change_cipher_spec"
      | .ok (some (21, _, b)) => return .failed s!"client alert: {alertName (rd8 b 1)}"
      | .ok (some (23, hdr, body)) =>
        match rd.open hdr body with
        | .error a =>
          match skipEarly earlyOffered skipped body.size a with
          | some n => skipped := n   -- §4.2.10: undecryptable early data, skipped
          | none => return ← fail (some a) s!"{alertName a} in handshake"
        | .ok ((content, ity), rd') =>
          rd := rd'
          if ity == 22 then cbuf := cbuf ++ content
          else if ity == 21 then return .failed s!"client alert: {alertName (rd8 content 1)}"
          else return ← fail (some 10) "unexpected record during handshake"
      | .ok (some (ty, _, _)) => return ← fail (some 10) s!"record type {ty} during handshake"
      | .ok none => return .failed "connection closed during handshake"
  unless finished do return ← fail (some 10) "no client Finished"
  let (cAp, sAp) := appSecrets secrets.master transcript
  return .tls {
    t, rbuf
    hsbuf := ← IO.mkRef ByteArray.empty
    rd := ← IO.mkRef (Dir.ofSecret cAp)
    wr := ← IO.mkRef (Dir.ofSecret sAp)
    closed := ← IO.mkRef false
    failed := ← IO.mkRef false
    serverName := ch.serverName
    alpn }

/-- Run the server handshake with one identity per name: `pick` chooses it for the SNI name (or
the default); it is still checked (`serverDecide`) before use. -/
def accept (t : Transport) (pick : Option String → Option Identity) (ms : Nat) : Async Accepted :=
  acceptWith t (fun n => (pick n).toList) ms

namespace Conn

/-- Send `data` as records of type `ty` of at most 2^14 bytes (`Dir.sendStep` inside
    `modifyGet`: the stored direction is the one after these records). -/
def sendRecords (c : Conn) (ty : UInt8) (data : ByteArray) : Async Unit := do
  if ← c.failed.get then throw <| IO.userError "TLS: connection failed"
  match ← c.wr.modifyGet (Dir.sendStep ty data) with
  | some r => c.t.send r
  | none => c.failed.set true; throw <| IO.userError "TLS: sequence numbers exhausted"

/-- Send application data, split into records of at most 2^14 bytes (`Dir.sealAll`). -/
def write (c : Conn) (data : ByteArray) : Async Unit := do
  if data.size == 0 then return
  c.sendRecords 23 data

/-- Fail the connection: mark it failed, send `alert` (if any) sealed under the current sending
    direction (`alertRecord`, best effort), throw `msg`. -/
def failWith (c : Conn) (msg : String) (alert : Option Nat) : Async α := do
  let wasFailed ← c.failed.get
  c.failed.set true
  if let some a := alert then
    unless wasFailed do
      match ← c.wr.modifyGet (fun d => match alertRecord (some d) a with
          | some (r, some d') => (some r, d')
          | _ => (none, d)) with
      | some r => try c.t.send r catch _ => pure ()
      | none => pure ()
  throw <| IO.userError msg

/-- Post-handshake messages from the client (KeyUpdate) through `postHandshake`. -/
partial def handlePostHandshake (c : Conn) : Async Unit := do
  match parseHs (← c.hsbuf.get) with
  | none => pure ()
  | some (ty, body, rest) =>
    c.hsbuf.set rest
    match postHandshake false ty body rest with
    | .keyUpdate requested =>
      c.rd.modify fun d => Dir.ofSecret (nextTrafficSecret d.secret)
      if requested then
        c.sendRecords 22 (hsMsg 24 (u8 0))   -- under the old key (§4.6.3), then switch
        c.wr.modify fun d => Dir.ofSecret (nextTrafficSecret d.secret)
    | .ignore => pure ()
    | .fatal a => c.failWith s!"TLS: unexpected post-handshake message {ty}" (some a)
    handlePostHandshake c

/-- Next chunk of application data: `none` = timed out, `some none` = the peer sent close_notify.

**Contract** (same as the client's `Conn.read`): `some none` is returned ONLY after a real
close_notify (an authenticated alert record: `readStep` = `closeNotify`, `readOutcome` =
`endOfData`). Every other end of the stream throws: transport EOF without close_notify
(`truncationError`), bad record MAC, a received alert other than close_notify, a too-long record
(refused from its header alone), or any other fatal error; for an error it detected itself it
first sends the alert, sealed. After a throw, `write` and `close` send nothing more. Each record
is classified by `readStep`, and the action is `readOutcome`'s. -/
partial def read (c : Conn) (ms : Nat) : Async (Option (Option ByteArray)) := do
  if ← c.failed.get then throw <| IO.userError "TLS: connection failed"
  if ← c.closed.get then return some none
  let dispatch (act : ReadAction) : Async (Option (Option ByteArray)) := do
    match act with
    | .deliver content d' =>
      c.rd.set d'
      if content.size == 0 then c.read ms else return some (some content)
    | .handshake content d' =>
      c.rd.set d'
      c.hsbuf.modify (· ++ content)
      handlePostHandshake c
      c.read ms
    | .endOfData => c.closed.set true; return some none
    | .fail msg alert => c.failWith msg alert
  let buf ← c.rbuf.get
  -- a too-long record is refused from its header, before its body is waited for (§5.1, §5.2)
  if buf.size ≥ 5 then
    if let some a := checkRecordLen (rd8 buf 0) (rd16 buf 3) then
      return ← dispatch (readOutcome (.fatal a))
  -- Distinguish a timeout from a close: try one receive ourselves when no full record is buffered.
  if buf.size < 5 || buf.size < 5 + rd16 buf 3 then
    match ← c.t.recv ms with
    | none => return none
    | some none => return ← dispatch (readOutcome (readStep (← c.rd.get) false none))
    | some (some d) =>
      if d.size == 0 then return ← dispatch (readOutcome (readStep (← c.rd.get) false none))
      c.rbuf.modify (· ++ d)
      return ← c.read ms
  let rr ← readRecord c.t c.rbuf ms
  let d ← c.rd.get
  let pending := (← c.hsbuf.get).size != 0
  dispatch (readOutcome (match rr with
    | .error a => ReadEvent.fatal a
    | .ok r => readStep d pending r))

/-- Send close_notify (unless the connection failed). -/
def close (c : Conn) : Async Unit := do
  if ← c.failed.get then return
  try c.sendRecords 21 (alertBody 0) catch _ => pure ()

end Conn
end LeanTLS.Server
