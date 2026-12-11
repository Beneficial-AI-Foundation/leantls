import Std.Async
import LeanTLS.Client
import LeanTLS.ServerMessages
/-!
# TLS 1.3 server connection (IO)

An `Async` shell around the pure server side (`ServerMessages`, `Sign`, `KeySchedule`,
`Record`) and the pure record functions in `Client.lean` (`Dir.seal`, `Dir.open`, `readStep`,
`postHandshake`, `checkFinished`, `x25519Shared`): it reads and writes records over a
caller-supplied `Transport`, so the caller keeps control of sockets and timeouts. The protocol
decisions are those pure functions (see `LeanTLS/Requirements.lean`); this IO code is not verified.

Handshake: ClientHello → ServerHello, (CCS), {EncryptedExtensions, Certificate,
CertificateVerify, Finished} → client {Finished}, which is checked. Then application data in
both directions, KeyUpdate, close_notify. Unsupported: HelloRetryRequest, resumption, 0-RTT,
client certificates (the server never asks for them).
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

def alert (t : Transport) (code : Nat) : Async Unit := do
  try t.send (record 21 (u8 2 ++ u8 code)) catch _ => pure ()

/-- One raw record `(type, header, body)`; `none` on close, timeout, or a too-long record
(`checkRecordLen`, after sending `record_overflow`). -/
partial def readRecord (t : Transport) (rbuf : IO.Ref ByteArray) (ms : Nat) :
    Async (Option (Nat × ByteArray × ByteArray)) := do
  let buf ← rbuf.get
  if buf.size ≥ 5 then
    let len := rd16 buf 3
    if let some a := checkRecordLen (rd8 buf 0) len then alert t a; return none
    if buf.size ≥ 5 + len then
      rbuf.set (buf.extract (5 + len) buf.size)
      return some (rd8 buf 0, buf.extract 0 5, buf.extract 5 (5 + len))
  match ← t.recv ms with
  | some (some d) =>
    if d.size == 0 then return none
    rbuf.modify (· ++ d)
    readRecord t rbuf ms
  | _ => return none

/-- §4, §5.1: the first handshake message must be a ClientHello (1) that ends its record (it
precedes a key change); otherwise `unexpected_message` (10). `accept` calls this. -/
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

/-- Seal handshake bytes into as many records as needed, starting at sequence number `seq`. -/
def sealChunks (keys : TrafficKeys) (seq : Nat) (ty : UInt8) (data : ByteArray) : ByteArray × Nat :=
  go (data.size / 16384 + 1) 0 seq ByteArray.empty
where
  go : Nat → Nat → Nat → ByteArray → ByteArray × Nat
    | 0, _, s, acc => (acc, s)
    | fuel + 1, off, s, acc =>
      if off ≥ data.size && off > 0 then (acc, s) else
      let n := min 16384 (data.size - off)
      let acc := acc ++ sealRecord keys.key keys.iv s ty (data.extract off (off + n))
      if off + n ≥ data.size then (acc, s + 1) else go fuel (off + n) (s + 1) acc

/-- Run the server handshake. `pick` chooses the identity for the SNI name (or the default).
`ms` is the timeout for each read. -/
def accept (t : Transport) (pick : Option String → Option Identity) (ms : Nat) : Async Accepted := do
  let rbuf ← IO.mkRef ByteArray.empty
  -- First bytes: a TLS handshake record starts with 0x16.
  let first ← match ← t.recv ms with
    | some (some d) => pure d
    | _ => return .failed "no data"
  if first.size == 0 then return .failed "no data"
  if byteAt first 0 != 22 then return .plain first
  rbuf.set first
  -- Collect the ClientHello (it may span several records).
  let mut hs := ByteArray.empty
  let mut chMsg : Option (ByteArray × ByteArray) := none
  for _ in [0:64] do
    match parseHs hs with
    | some (ty, body, rest) =>
      if let some a := checkFirstMessage ty rest then
        alert t a; return .failed "expected a ClientHello that ends its record"
      chMsg := some (hsMsg 1 body, body); break
    | none =>
      match ← readRecord t rbuf ms with
      | some (22, _, b) =>
        if let some a := checkPlainFragment 22 b then
          alert t a; return .failed "empty handshake record"
        hs := hs ++ b
      | _ => return .failed "connection closed before ClientHello"
  let some (chRaw, chBody) := chMsg | alert t 50; return .failed "ClientHello too large"
  let ch ← match Parser.run parseClientHello chBody with
    | .ok ch => pure ch
    | .error e => alert t 50; return .failed s!"bad ClientHello: {e}"
  let some ident := pick ch.serverName | alert t 112; return .failed "no certificate for this name"
  match serverChoice ch ident.key.scheme with
  | .alert code => alert t code; return .failed s!"negotiation failed (alert {code})"
  | .accept group peer _ alpn =>
  -- Ephemeral key exchange
  let rnd ← IO.getRandomBytes 32
  let (pub, shared?) :=
    if group == GROUP_X25519 then
      (X25519.publicKey rnd, x25519Shared rnd peer)
    else
      let (d, p) := EC.p256Keygen rnd
      (p, EC.p256Shared d peer)
  let some shared := shared? | alert t 47; return .failed "invalid key share"
  let srvRandom ← IO.getRandomBytes 32
  let sh := serverHello srvRandom ch.sessionId group pub
  let transcript := chRaw ++ sh
  let secrets := handshakeSecrets shared transcript
  let salt ← IO.getRandomBytes 32
  let some (flight, transcript) := serverFlight secrets transcript ident.chain ident.key alpn salt
    | alert t 80; return .failed "signing failed"
  let sKeys := trafficKeys secrets.serverHs
  let (sealed, _) := sealChunks sKeys 0 22 flight
  t.send (record 22 sh ++ ofHex "140303000101" ++ sealed)
  -- Client Finished (`checkFinished`); it must end its record (§5.1)
  let mut cbuf := ByteArray.empty
  let mut rd := Dir.ofSecret secrets.clientHs
  let mut finished := false
  for _ in [0:16] do
    if finished then break
    match parseHs cbuf with
    | some (ty, body, rest) =>
      if let some a := checkClientFinished secrets.clientHs transcript ty body rest then
        alert t a; return .failed s!"client Finished rejected (alert {a})"
      finished := true
    | none =>
      match ← readRecord t rbuf ms with
      | some (20, _, b) =>
        unless isCompatCCS b do alert t 10; return .failed "bad change_cipher_spec"
      | some (21, _, b) => return .failed s!"client alert: {alertName (rd8 b 1)}"
      | some (23, hdr, body) =>
        match rd.open hdr body with
        | .error a => alert t a; return .failed s!"{alertName a} in handshake"
        | .ok ((content, ity), rd') =>
          rd := rd'
          if ity == 22 then cbuf := cbuf ++ content
          else if ity == 21 then return .failed s!"client alert: {alertName (rd8 content 1)}"
          else alert t 10; return .failed "unexpected record during handshake"
      | _ => return .failed "connection closed during handshake"
  unless finished do return .failed "no client Finished"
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

namespace Conn

/-- Send application data, split into records of at most 2^14 bytes (`Dir.sealAll`). -/
def write (c : Conn) (data : ByteArray) : Async Unit := do
  if data.size == 0 then return
  if ← c.failed.get then throw <| IO.userError "TLS: connection failed"
  let d ← c.wr.get
  let some (sealed, d') := d.sealAll 23 data
    | do c.failed.set true; throw <| IO.userError "TLS: sequence numbers exhausted"
  c.wr.set d'
  c.t.send sealed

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
        let d ← c.wr.get
        if let some (r, _) := d.seal 22 (hsMsg 24 (u8 0)) then c.t.send r   -- old key (§4.6.3)
        c.wr.set (Dir.ofSecret (nextTrafficSecret d.secret))
    | .ignore => pure ()
    | .fatal _ =>
      c.failed.set true
      throw <| IO.userError s!"TLS: unexpected post-handshake message {ty}"
    handlePostHandshake c

/-- Next chunk of application data: `none` = timed out, `some none` = the peer sent close_notify.

**Contract** (same as the client's `Conn.read`): `some none` is returned ONLY after a real
close_notify (an authenticated alert record, `readStep` = `closeNotify`). Every other end of the
stream throws: transport EOF without close_notify (`truncationError`), bad record MAC, a received
alert other than close_notify, a too-long record, or any other fatal error. After a throw,
`write` and `close` send nothing more. Each record is classified by `readStep`. -/
partial def read (c : Conn) (ms : Nat) : Async (Option (Option ByteArray)) := do
  if ← c.failed.get then throw <| IO.userError "TLS: connection failed"
  if ← c.closed.get then return some none
  let fail (msg : String) : Async (Option (Option ByteArray)) := do
    c.failed.set true
    throw <| IO.userError msg
  let buf ← c.rbuf.get
  -- Distinguish a timeout from a close: try one receive ourselves when no full record is buffered.
  if buf.size < 5 || buf.size < 5 + rd16 buf 3 then
    match ← c.t.recv ms with
    | none => return none
    | some none => return ← fail truncationError
    | some (some d) =>
      if d.size == 0 then return ← fail truncationError
      c.rbuf.modify (· ++ d)
      return ← c.read ms
  let r ← readRecord c.t c.rbuf ms
  let d ← c.rd.get
  match readStep d ((← c.hsbuf.get).size != 0) r with
  | .data content d' =>
    c.rd.set d'
    if content.size == 0 then c.read ms else return some (some content)
  | .handshake content d' =>
    c.rd.set d'
    c.hsbuf.modify (· ++ content)
    handlePostHandshake c
    c.read ms
  | .closeNotify => c.closed.set true; return some none
  | .truncated => fail truncationError
  | .peerAlert _ desc => fail s!"TLS: client alert: {alertName desc}"
  | .fatal a => fail s!"TLS: {alertName a}"

/-- Send close_notify (unless the connection failed). -/
def close (c : Conn) : Async Unit := do
  if ← c.failed.get then return
  try
    let d ← c.wr.get
    if let some (r, d') := d.seal 21 (ofHex "0100") then
      c.t.send r
      c.wr.set d'
  catch _ => pure ()

end Conn
end LeanTLS.Server
