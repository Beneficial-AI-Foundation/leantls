import Std.Async
import LeanTLS.Messages
import LeanTLS.ExtBlock
import LeanTLS.KeySchedule
import LeanTLS.X25519
import LeanTLS.X509
import Std.Time
/-!
# TLS 1.3 client connection (IO)

The file has two halves.

**Pure core** (first half): every protocol decision the connection makes is a pure function here,
and `LeanTLS/Requirements.lean` states RFC 8446 requirements as theorems about them:
* `Dir.seal` / `Dir.open` — record protection with per-direction 64-bit sequence numbers (§5);
* `helloStep` — what to do with a ServerHello or HelloRetryRequest (§4.1.3, §4.1.4, §4.2);
* `flightStep` — the state machine for the server's encrypted flight, including the
  EncryptedExtensions, Certificate, CertificateVerify and Finished checks (§4.3, §4.4, App. A);
  `authStep` adds the CertificateRequest, and `clientFinalFlight` is what the client sends back
  (an empty Certificate when asked for one, then Finished; §4.3.2, §4.4.2);
* `readStep`, `postHandshake` — records and messages after the handshake (§4.6, §5, §6);
* `readOutcome` — what `Conn.read` does with each record: return data, return end-of-data (only
  for close_notify), or fail, sending which alert (§6, §6.1);
* `Dir.sendStep` — what every write stores and sends (`IO.Ref.modifyGet`, so the advanced
  direction is the one kept);
* `alertRecord` — the alert record the client sends: fatal level, plaintext only before it has
  handshake keys, sealed afterwards (§6, §6.2);
* `checkHsCCS` — the change_cipher_spec rule during the handshake (§5, §5.1).

**IO shell** (second half): sockets, buffers, refs and loops. It calls the functions above and acts
on their verdicts; the IO code itself is not verified, so each theorem's docstring says where it is
called. Some checks are still written inline in the IO (the message type of the first handshake
message, that the ServerHello and the server Finished end their records, the inner content type
during the handshake); each sends the alert it names. Every byte that is framed, encrypted,
decrypted, parsed or derived goes through `Record`, `AEAD`, `KeySchedule` and `Messages`.

**Authentication:** the server's chain is validated against the system roots by `X509.validate`:
the leaf is the first certificate sent, is inside its validity period, has no unknown critical
extension, allows serverAuth and names the host (RFC 6125 rule, `X509.hostMatches_iff`); above it
is a path of at most 8 of the certificates the server sent, each signed by the next one's key with
matching names; every issuer has `cA=TRUE`, `keyCertSign` when keyUsage is present, is inside its
validity period, has no unknown critical extension and has a pathLenConstraint at least the number
of intermediates below it; the top certificate is a trusted root or is signed by one
(`X509.validate_sound`, `X509.validate_pathLen`; signature verification itself is a black box
there). Path search does at most `9·(8+R)` signature checks for `R` roots
(`X509.validate_sigChecks`). Its CertificateVerify
signature is checked with the leaf key, and the server Finished MAC is checked. `insecure := true`
skips the certificate and CertificateVerify checks (for testing only). Revocation is not checked.
On every error it detects itself the client sends the fatal alert its error message names
(best effort: a failure to send is ignored), then fails; it sends none when the server sent an
alert or closed the connection.
-/
namespace LeanTLS
open Std.Async Std.Net TLS13 Record

/-! ## Pure core: record protection with sequence numbers (RFC 8446 §5.3) -/

/-- One direction of a connection: traffic keys, the traffic secret (for KeyUpdate) and the
    sequence number of the next record. Reading and writing each have their own `Dir`. -/
structure Dir where
  keys : TrafficKeys
  secret : ByteArray
  seq : Nat

/-- A fresh direction for a traffic secret: sequence number 0 (§5.3). -/
def Dir.ofSecret (s : ByteArray) : Dir := { keys := trafficKeys s, secret := s, seq := 0 }

/-- Sequence numbers are 64-bit and MUST NOT wrap (§5.3): `seq` must stay below this. -/
def seqLimit : Nat := 2 ^ 64

/-- Protect one record with the current sequence number and advance it by one; `none` (terminate)
    once the 64-bit sequence space is used up. -/
def Dir.seal (d : Dir) (ty : UInt8) (content : ByteArray) : Option (ByteArray × Dir) :=
  if d.seq < seqLimit then
    some (sealRecord d.keys.key d.keys.iv d.seq ty content, { d with seq := d.seq + 1 })
  else none

/-- Open one protected record with the current sequence number (through `Record.openChecked`)
    and advance it by one. -/
def Dir.open (d : Dir) (hdr body : ByteArray) : Except Nat ((ByteArray × UInt8) × Dir) :=
  if d.seq < seqLimit then
    match openChecked d.keys.key d.keys.iv d.seq hdr body with
    | .ok r => .ok (r, { d with seq := d.seq + 1 })
    | .error a => .error a
  else .error 80

/-- Seal `data` as consecutive records of at most 2^14 bytes (§5.1) with `Dir.seal`
    (`Requirements.sealAll_spec`). -/
def Dir.sealAll (d : Dir) (ty : UInt8) (data : ByteArray) : Option (ByteArray × Dir) :=
  go (data.size / 16384 + 1) 0 d ByteArray.empty
where
  go : Nat → Nat → Dir → ByteArray → Option (ByteArray × Dir)
    | 0, _, d, acc => some (acc, d)
    | fuel + 1, off, d, acc =>
      let n := min 16384 (data.size - off)
      match d.seal ty (data.extract off (off + n)) with
      | none => none
      | some (r, d') =>
        if off + n ≥ data.size then some (acc ++ r, d') else go fuel (off + n) d' (acc ++ r)

/-- One write on a connection: seal `data` as records of type `ty` (`Dir.sealAll`) and return
    the bytes to send together with the direction to store. Both `Conn`s store exactly the second
    component (`IO.Ref.modifyGet`), so the next write continues from the advanced sequence number
    (`Requirements.T2_writes`). `none` (direction unchanged) when the 64-bit sequence space would
    be exceeded; the caller then fails the connection. -/
def Dir.sendStep (ty : UInt8) (data : ByteArray) (d : Dir) : Option ByteArray × Dir :=
  match d.sealAll ty data with
  | some (out, d') => (some out, d')
  | none => (none, d)

/-! ## Pure core: alerts (RFC 8446 §6) -/

def alertName : Nat → String
  | 0 => "close_notify" | 10 => "unexpected_message" | 20 => "bad_record_mac"
  | 22 => "record_overflow" | 40 => "handshake_failure" | 42 => "bad_certificate" | 47 => "illegal_parameter"
  | 48 => "unknown_ca" | 50 => "decode_error" | 51 => "decrypt_error" | 70 => "protocol_version"
  | 71 => "insufficient_security" | 80 => "internal_error" | 109 => "missing_extension"
  | 110 => "unsupported_extension" | 112 => "unrecognized_name" | 116 => "certificate_required"
  | 120 => "no_application_protocol"
  | n => s!"alert {n}"

/-- The error `Conn.read` throws when the transport ends without close_notify (RFC 8446 §6.1):
    the data received so far may be truncated. -/
def truncationError : String := "TLS: truncated: connection closed without close_notify"

/-- Is this the truncation error of `Conn.read`? -/
def isTruncation (e : IO.Error) : Bool := toString e == truncationError

/-- An alert message (§6): level `warning` (1) for close_notify, `fatal` (2) for every other
    description (§6.2: "all alerts ... MUST be sent with AlertLevel=fatal" other than the closure
    alerts). -/
def alertBody (a : Nat) : ByteArray := u8 (if a = 0 then 1 else 2) ++ u8 a

/-- The record carrying alert `a`. `prot = none` while the sender has no traffic key for sending
    yet (before the client processed a ServerHello, before the server sent one): then a plaintext
    alert record. Otherwise the alert is protected under the current sending direction, like every
    other record after the keys change (§5: alerts are "encrypted as specified by the current
    connection state"). Also returns the advanced direction. -/
def alertRecord (prot : Option Dir) (a : Nat) : Option (ByteArray × Option Dir) :=
  match prot with
  | none => some (u8 21 ++ be16 0x0303 ++ be16 2 ++ alertBody a, none)
  | some d => (d.seal 21 (alertBody a)).map fun (r, d') => (r, some d')

/-! ## Pure core: key exchange -/

/-- X25519 shared secret with the checks of RFC 8446 §7.4.2 / RFC 7748 §6.1: the peer's share is
    32 bytes, and an all-zero result is rejected. Client and server both use this. -/
def x25519Shared (priv peer : ByteArray) : Option ByteArray :=
  if peer.size ≠ 32 then none else
  let z := X25519.x25519 priv peer
  if z = zeros 32 then none else some z

/-! ## Pure core: ServerHello and HelloRetryRequest (RFC 8446 §4.1.3, §4.1.4, §4.2) -/

/-- The last 8 bytes of ServerHello.random of a TLS 1.3 server negotiating TLS 1.2 / ≤ 1.1. -/
def downgradeTLS12 : ByteArray := ofHex "444f574e47524401"
def downgradeTLS11 : ByteArray := ofHex "444f574e47524400"

/-- Extensions in our ClientHello: server_name, supported_groups, signature_algorithms, ALPN,
    supported_versions, psk_key_exchange_modes, signature_algorithms_cert, key_share (and a
    cookie only to echo one). -/
def offeredExts : List Nat := [0, 10, 13, 16, 43, 45, 50, 51]

/-- §4.2 extension rules for a received extension block: no type twice (`illegal_parameter`);
    every type must be allowed in this message; a type we never offered is
    `unsupported_extension` (110), one we offered but that does not belong here is
    `illegal_parameter` (47). -/
def extCheck (offered allowed types : List Nat) : Option Nat :=
  if !decide types.Nodup then some 47
  else match types.find? (fun e => !allowed.contains e) with
    | none => none
    | some e => if offered.contains e then some 47 else some 110

/-- Checks shared by ServerHello and HelloRetryRequest, in RFC order:
    App. D.5 (`legacy_version` ≤ 0x0300 → `protocol_version`); §4.2.1 (no supported_versions means
    TLS ≤ 1.2: the §4.1.3 downgrade sentinel → `illegal_parameter`, otherwise `protocol_version`;
    a selected version other than 0x0304 → `illegal_parameter`); §4.1.3 (session id echo, cipher
    suite offered, compression 0 → `illegal_parameter`); §4.2 (`extCheck`). -/
def checkHelloCommon (sid : ByteArray) (allowed : List Nat) (sh : ServerHello) : Option Nat :=
  if sh.legacyVersion ≤ 0x0300 then some 70
  else if !sh.extTypes.contains 43 then
    let tail := sh.random.extract 24 32
    if tail = downgradeTLS12 ∨ tail = downgradeTLS11 then some 47 else some 70
  else if sh.version ≠ 0x0304 then some 47
  else if sh.sessionIdEcho ≠ sid then some 47
  else if sh.cipherSuite ≠ TLS_CHACHA20_POLY1305_SHA256 then some 47
  else if sh.compression ≠ 0 then some 47
  else extCheck offeredExts allowed sh.extTypes

/-- What to do after a ServerHello-type message. -/
inductive HelloStep where
  /-- HelloRetryRequest accepted: send a second ClientHello with a share for `group`
      (the same share again if `group` is unchanged) and this cookie. -/
  | retry (group : Nat) (cookie : Option ByteArray)
  /-- ServerHello accepted. -/
  | proceed
  /-- Abort the handshake with this alert. -/
  | abort (alert : Nat)
  deriving Inhabited

/-- The client's decision on a ServerHello or HelloRetryRequest `sh`. `sid` is the session id we
    sent, `group` the group of the key share in our latest ClientHello, `hrr` the
    HelloRetryRequest already received (if any). `connect` calls this on every ServerHello. -/
def helloStep (sid : ByteArray) (group : Nat) (hrr : Option ServerHello) (sh : ServerHello) :
    HelloStep :=
  if sh.isHRR then
    if hrr.isSome then .abort 10                          -- §4.1.4: second HelloRetryRequest
    else match checkHelloCommon sid [43, 51, 44] sh with
      | some a => .abort a
      | none =>
        if sh.extTypes.contains 51 then
          if ¬(sh.keyShareGroup = GROUP_X25519 ∨ sh.keyShareGroup = GROUP_SECP256R1) then
            .abort 47                                       -- §4.2.8: not in supported_groups
          else if sh.keyShareGroup = group then .abort 47   -- §4.2.8: we already sent that share
          else .retry sh.keyShareGroup sh.cookie
        else if sh.cookie.isSome then .retry group sh.cookie
        else .abort 47                                      -- §4.1.4: would not change the ClientHello
  else
    match checkHelloCommon sid [43, 51] sh with
    | some a => .abort a
    | none =>
      if !sh.extTypes.contains 51 then .abort 109           -- (EC)DHE needs key_share
      else if sh.keyShareGroup ≠ group then .abort 47       -- §4.2.8
      else match hrr with
        | some h => if sh.cipherSuite ≠ h.cipherSuite then .abort 47 else .proceed   -- §4.1.4
        | none => .proceed

/-! ## Pure core: the server's encrypted flight (RFC 8446 §4.3, §4.4, Appendix A) -/

/-- Client states while reading the server's encrypted flight (RFC 8446 Appendix A.1,
    certificate authentication, no PSK). -/
inductive CState where
  | waitEE | waitCertCR | waitCV | waitFinished | connected
  deriving DecidableEq, Repr, Inhabited

/-- Appendix A.1 transitions: EncryptedExtensions (8), Certificate (11), CertificateVerify (15),
    Finished (20), in that order; anything else is `unexpected_message`. (A CertificateRequest
    after EncryptedExtensions is handled by `authStep`, which wraps this.) -/
def clientStep (st : CState) (ty : Nat) : Option CState :=
  match st with
  | .waitEE => if ty = 8 then some .waitCertCR else none
  | .waitCertCR => if ty = 11 then some .waitCV else none
  | .waitCV => if ty = 15 then some .waitFinished else none
  | .waitFinished => if ty = 20 then some .connected else none
  | .connected => none

/-- Extensions EncryptedExtensions may carry, of those we offer: server_name, supported_groups,
    ALPN (RFC 8446 §4.2 table). -/
def eeAllowed : List Nat := [0, 10, 16]

/-- §4.3.1: malformed → `decode_error`; then `extCheck` (forbidden → `illegal_parameter`,
    unsolicited → `unsupported_extension`). -/
def checkEncryptedExtensions (body : ByteArray) : Option Nat :=
  match Parser.run parseEncryptedExtensions body with
  | .error _ => some 50
  | .ok types => extCheck offeredExts eeAllowed types

/-- §4.4.2: the server's certificate list; malformed or empty → `decode_error` (§4.4.2.4), a
    non-empty `certificate_request_context` → `illegal_parameter`, an extension in a
    CertificateEntry → `unsupported_extension` (the client asks for none, §4.4.2, §4.2). -/
def certificateChain (body : ByteArray) : Except Nat (List ByteArray) :=
  match Parser.run parseCertificateCtx body with
  | .error _ => .error 50
  | .ok (ctx, es) =>
    if ctx.size ≠ 0 then .error 47
    else if es.isEmpty then .error 50
    else if es.any (fun e => e.2.size != 0) then .error 110
    else .ok (es.map (·.1))

/-- §4.4.3: verify the CertificateVerify signature with the leaf key over
    `X509.certVerifyContent (Transcript-Hash(transcript))`; failure → `decrypt_error` (51). -/
def checkCertVerify (key : X509.PubKey) (transcript body : ByteArray) : Option Nat :=
  match Parser.run parseCertVerify body with
  | .error _ => some 50
  | .ok (scheme, sig) =>
    if X509.verifyCertificateVerify key scheme sig (SHA256.hash transcript) then none else some 51

/-- §4.4.4: the peer's Finished must equal `finishedVerify baseKey transcript`; otherwise
    `decrypt_error` (51). Client and server both use this. -/
def checkFinished (baseKey transcript body : ByteArray) : Option Nat :=
  if ctEq body (finishedVerify baseKey transcript) then none else some 51

/-- Progress through the server's encrypted flight. -/
structure Flight where
  st : CState := .waitEE
  /-- Handshake transcript so far (ClientHello … last message processed). -/
  transcript : ByteArray
  certs : List ByteArray := []
  /-- The validated leaf certificate (`none` when insecure). -/
  leaf : Option X509.Cert := none

/-- Process one handshake message of the server's encrypted flight. `serverHs` is the server
    handshake traffic secret; `validate` is the chain check (`X509.validate roots · host now`),
    or `none` when `insecure`. `connect` calls this on every message of the flight. The state
    changes exactly as `clientStep` says (`Requirements.flightStep_clientStep`). -/
def flightStep (serverHs : ByteArray) (validate : Option (List ByteArray → Except String X509.Cert))
    (f : Flight) (ty : Nat) (body : ByteArray) : Except (Nat × String) Flight :=
  let t := f.transcript ++ hsMsg ty body
  match f.st with
  | .waitEE =>
    if ty ≠ 8 then .error (10, s!"unexpected handshake message {ty}") else
    match checkEncryptedExtensions body with
    | some a => .error (a, "bad EncryptedExtensions")
    | none => .ok { f with st := .waitCertCR, transcript := t }
  | .waitCertCR =>
    if ty ≠ 11 then .error (10, s!"unexpected handshake message {ty}") else
    match certificateChain body with
    | .error a => .error (a, "bad Certificate message")
    | .ok certs =>
      match validate with
      | none => .ok { f with st := .waitCV, transcript := t, certs }
      | some v =>
        match v certs with
        | .error e => .error (42, s!"certificate verify failed: {e}")
        | .ok l => .ok { f with st := .waitCV, transcript := t, certs, leaf := some l }
  | .waitCV =>
    if ty ≠ 15 then .error (10, s!"unexpected handshake message {ty}") else
    match validate, f.leaf with
    | none, _ => .ok { f with st := .waitFinished, transcript := t }
    | some _, none => .error (80, "CertificateVerify without a validated certificate")
    | some _, some l =>
      match checkCertVerify l.key f.transcript body with
      | some a => .error (a, "CertificateVerify signature invalid")
      | none => .ok { f with st := .waitFinished, transcript := t }
  | .waitFinished =>
    if ty ≠ 20 then .error (10, s!"unexpected handshake message {ty}") else
    match checkFinished serverHs f.transcript body with
    | some a => .error (a, "server Finished MAC mismatch")
    | none => .ok { f with st := .connected, transcript := t }
  | .connected => .error (10, s!"unexpected handshake message {ty}")

/-- `flightStep` over a list of messages (the IO loop in `connect` is this, one message at a time,
    stopping at `connected`). -/
def flightRun (serverHs : ByteArray) (validate : Option (List ByteArray → Except String X509.Cert))
    (f : Flight) : List (Nat × ByteArray) → Except (Nat × String) Flight
  | [] => .ok f
  | (ty, body) :: ms =>
    match flightStep serverHs validate f ty body with
    | .error e => .error e
    | .ok f' => flightRun serverHs validate f' ms

/-! ## Pure core: CertificateRequest and the client's last flight (RFC 8446 §4.3.2, §4.4.2) -/

/-- The server's flight with the CertificateRequest the client received, if any. -/
structure AuthFlight where
  f : Flight
  /-- `certificate_request_context` of the CertificateRequest received (`none`: no request). -/
  certReq : Option ByteArray := none

/-- One message of the server's flight, with CertificateRequest (Appendix A.1: in WAIT_CERT_CR a
CertificateRequest moves to WAIT_CERT, where only Certificate may follow). A CertificateRequest
right after EncryptedExtensions, the first one, is checked (`checkCertificateRequest`, its alert
on failure) and added to the transcript; every other message is `flightStep`'s (so a second
CertificateRequest, or one in any other state, is `unexpected_message`). `connect` calls this on
every message of the flight. -/
def authStep (serverHs : ByteArray) (validate : Option (List ByteArray → Except String X509.Cert))
    (a : AuthFlight) (ty : Nat) (body : ByteArray) : Except (Nat × String) AuthFlight :=
  if ty = 13 ∧ a.f.st = .waitCertCR ∧ a.certReq.isNone then
    match checkCertificateRequest body with
    | .error al => .error (al, "bad CertificateRequest")
    | .ok ctx => .ok { f := { a.f with transcript := a.f.transcript ++ hsMsg 13 body },
                       certReq := some ctx }
  else
    match flightStep serverHs validate a.f ty body with
    | .ok f' => .ok { a with f := f' }
    | .error e => .error e

/-- `authStep` over a list of messages (the flight loop in `connect`). -/
def authRun (serverHs : ByteArray) (validate : Option (List ByteArray → Except String X509.Cert))
    (a : AuthFlight) : List (Nat × ByteArray) → Except (Nat × String) AuthFlight
  | [] => .ok a
  | (ty, body) :: ms =>
    match authStep serverHs validate a ty body with
    | .error e => .error e
    | .ok a' => authRun serverHs validate a' ms

/-- A Certificate message with this `certificate_request_context` and an empty
`certificate_list` (§4.4.2): `vec8 ctx ‖ 00 00 00`. -/
def emptyCertificate (ctx : ByteArray) : ByteArray := hsMsg 11 (vec8 ctx ++ be24 0)

/-- The handshake messages the client sends after the server Finished (§4.4.2, §4.4.4): when
the server sent a CertificateRequest, a Certificate echoing its context with no certificates
(LeanTLS has no client certificate) and then Finished over the transcript including that
Certificate; otherwise Finished only. `connect` seals these under the client handshake key. -/
def clientFinalFlight (clientHs : ByteArray) (a : AuthFlight) : ByteArray :=
  let cert := match a.certReq with
    | some ctx => emptyCertificate ctx
    | none => ByteArray.empty
  cert ++ hsMsg 20 (finishedVerify clientHs (a.f.transcript ++ cert))

/-- The middlebox-compatibility change_cipher_spec record (Appendix D.4): type 20, version
0x0303, one byte 0x01. Both sides send exactly this. -/
def compatCCS : ByteArray := ofHex "140303000101"

/-- The plaintext record carrying a ClientHello: version 0x0301 for the initial one, 0x0303 for
the one after a HelloRetryRequest (§5.1, Appendix D). -/
def chRecord (initial : Bool) (ch : ByteArray) : ByteArray :=
  u8 22 ++ be16 (if initial then 0x0301 else 0x0303) ++ be16 ch.size ++ ch

/-- §5, §5.1: during the handshake an unprotected change_cipher_spec record is dropped only when
    it is the single byte 0x01 and no handshake message is partly received (handshake messages
    "MUST NOT be interleaved with other record types"); otherwise `unexpected_message` (10).
    `readPlainHs` and the flight loop of `connect` (client), the ClientHello and Finished loops of
    `Server.accept` call this on every CCS record. -/
def checkHsCCS (pending : Bool) (b : ByteArray) : Option Nat :=
  if pending then some 10 else if isCompatCCS b then none else some 10

/-! ## Pure core: after the handshake (RFC 8446 §4.6, §5, §6) -/

/-- What one received record means after the handshake. -/
inductive ReadEvent where
  /-- Application data, authenticated under the current key and sequence number. -/
  | data (content : ByteArray) (d : Dir)
  /-- Post-handshake handshake bytes. -/
  | handshake (content : ByteArray) (d : Dir)
  /-- The peer sent close_notify. -/
  | closeNotify
  /-- The peer sent an error alert. -/
  | peerAlert (level desc : Nat)
  /-- The transport ended without close_notify (§6.1): possible truncation. -/
  | truncated
  /-- Terminate the connection with this alert. -/
  | fatal (alert : Nat)

/-- Classify one record read after the handshake. `r` is `(outer type, header, body)` or `none`
    on transport EOF; `hsPending` says a partial handshake message is buffered (§5.1: handshake
    messages must not be interleaved with other record types, so while one is pending only
    handshake records are accepted: data, alerts, close_notify included, are
    `unexpected_message`). `Conn.read` (client) and `Server.Conn.read` call this on every record. -/
def readStep (d : Dir) (hsPending : Bool) : Option (Nat × ByteArray × ByteArray) → ReadEvent
  | none => .truncated
  | some (ty, hdr, body) =>
    if ty ≠ 23 then .fatal 10      -- §5: no plaintext records (incl. change_cipher_spec) any more
    else match d.open hdr body with
      | .error a => .fatal a
      | .ok ((c, ity), d') =>
        if hsPending ∧ ity ≠ 22 then .fatal 10
        else if ity = 23 then .data c d'
        else if ity = 22 then .handshake c d'
        else if ity = 21 then
          match parseAlert c with
          | none => .fatal 50
          | some (lvl, desc) => if desc = 0 then .closeNotify else .peerAlert lvl desc
        else .fatal 10

/-- What `Conn.read` and `Server.Conn.read` do with a `ReadEvent`. -/
inductive ReadAction where
  /-- store the direction, return the data (an empty record: read on) -/
  | deliver (content : ByteArray) (d : Dir)
  /-- store the direction, buffer the bytes, handle complete post-handshake messages, read on -/
  | handshake (content : ByteArray) (d : Dir)
  /-- remember the close, report end-of-data -/
  | endOfData
  /-- mark the connection failed, send `alert` if there is one (`alertRecord`), throw `msg` -/
  | fail (msg : String) (alert : Option Nat)

/-- The read path's decision table (`Conn.read` and `Server.Conn.read` dispatch on exactly
    this): end-of-data only for close_notify (`readOutcome_endOfData`); a transport EOF without
    it fails with `truncationError` (§6.1); an alert is sent only for an error this side detected
    (`.fatal a` → alert `a`), never in answer to the peer's alert or EOF. -/
def readOutcome : ReadEvent → ReadAction
  | .data c d => .deliver c d
  | .handshake c d => .handshake c d
  | .closeNotify => .endOfData
  | .peerAlert _ desc => .fail s!"TLS: peer alert: {alertName desc}" none
  | .truncated => .fail truncationError none
  | .fatal a => .fail s!"TLS: {alertName a}" (some a)

/-- What to do with a post-handshake handshake message. -/
inductive PostHs where
  | ignore
  | keyUpdate (updateRequested : Bool)
  | fatal (alert : Nat)

/-- §4.6.3 KeyUpdate body: exactly one byte, 0 (`update_not_requested`) or 1
    (`update_requested`); another value → `illegal_parameter`, another length → `decode_error`. -/
def parseKeyUpdate (body : ByteArray) : Except Nat Bool :=
  if body.size ≠ 1 then .error 50
  else if byteAt body 0 = 0 then .ok false
  else if byteAt body 0 = 1 then .ok true
  else .error 47

/-- A post-handshake message of type `ty`; `rest` is what follows it in the buffer. A
    NewSessionTicket (4) is ignored when `acceptTickets` (client); a KeyUpdate (24) must end its
    record (§5.1, it precedes a key change); everything else (ClientHello, CertificateRequest,
    EndOfEarlyData, …) is `unexpected_message`. -/
def postHandshake (acceptTickets : Bool) (ty : Nat) (body rest : ByteArray) : PostHs :=
  if ty = 4 ∧ acceptTickets then .ignore
  else if ty = 24 then
    if rest.size ≠ 0 then .fatal 10
    else match parseKeyUpdate body with
      | .ok r => .keyUpdate r
      | .error a => .fatal a
  else .fatal 10

/-! ## IO shell -/

structure Conn where
  host : String
  sock : TCP.Socket.Client
  rbuf : IO.Ref ByteArray
  hsbuf : IO.Ref ByteArray
  rd : IO.Ref Dir
  wr : IO.Ref Dir
  /-- close_notify received: reads return `none`. -/
  closed : IO.Ref Bool
  /-- A fatal error happened: nothing more is sent or received (§6). -/
  failed : IO.Ref Bool
  /-- DER certificates the server presented (leaf first). -/
  peerCerts : List ByteArray
  /-- Chain validated against the trust store, hostname matched, CertificateVerify checked. -/
  verified : Bool
  leaf : Option X509.Cert
  /-- Key-exchange group used. -/
  group : String

def tlsError (msg : String) : IO α := throw <| IO.userError s!"TLS: {msg}"

/-- Read one raw record `(type, header, body)`; `.ok none` on TCP EOF; `.error a` for a header
    `checkRecordLen` refuses (`record_overflow`, checked as soon as the 5 header bytes are in). -/
partial def readRecord (sock : TCP.Socket.Client) (rbuf : IO.Ref ByteArray) :
    IO (Except Nat (Option (Nat × ByteArray × ByteArray))) := do
  let buf ← rbuf.get
  if buf.size ≥ 5 then
    let len := rd16 buf 3
    if let some a := checkRecordLen (rd8 buf 0) len then return .error a
    if buf.size ≥ 5 + len then
      rbuf.set (buf.extract (5 + len) buf.size)
      return .ok (some (rd8 buf 0, buf.extract 0 5, buf.extract 5 (5 + len)))
  match ← (sock.recv? 16384).block with
  | some d =>
    if d.size == 0 then return .ok none
    rbuf.modify (· ++ d)
    readRecord sock rbuf
  | none => return .ok none

def sendRaw (sock : TCP.Socket.Client) (b : ByteArray) : IO Unit := (sock.send b).block

/-- Send alert `a` under `prot` (`alertRecord`; best effort, a send error is ignored), then fail
    with `"TLS: <alert name>: msg"`. -/
def abortWith (sock : TCP.Socket.Client) (prot : Option Dir) (a : Nat) (msg : String) : IO α := do
  if let some (r, _) := alertRecord prot a then
    try sendRaw sock r catch _ => pure ()
  tlsError s!"{alertName a}: {msg}"

/-- Resolve and connect a TCP socket (IPv4 preferred). -/
def tcpConnect (host : String) (port : UInt16) : IO TCP.Socket.Client := do
  let addrs ← (DNS.getAddrInfo host (toString port)).block
  let ip ← match addrs.find? (·.family == .ipv4), addrs[0]? with
    | some a, _ => pure a
    | none, some a => pure a
    | none, none => throw <| IO.userError s!"DNS: no address for {host}"
  let sa : SocketAddress := match ip with
    | .v4 a => .v4 { addr := a, port := port }
    | .v6 a => .v6 { addr := a, port := port }
  let sock ← TCP.Socket.Client.mk
  (sock.connect sa).block
  return sock

/-- System root certificates. -/
structure TrustStore where
  roots : List X509.Cert

/-- Load roots from `$SSL_CERT_FILE` or the usual system bundle locations. -/
def TrustStore.load : IO TrustStore := do
  let candidates := ((← IO.getEnv "SSL_CERT_FILE").toList) ++
    ["/etc/ssl/cert.pem", "/etc/ssl/certs/ca-certificates.crt", "/etc/pki/tls/certs/ca-bundle.crt",
     "/etc/ssl/ca-bundle.pem", "/usr/local/etc/openssl/cert.pem", "/opt/homebrew/etc/openssl@3/cert.pem"]
  for f in candidates do
    if ← System.FilePath.pathExists f then
      let roots := (X509.pemCerts (← IO.FS.readFile f)).filterMap (fun d => (X509.parse d).toOption)
      unless roots.isEmpty do return { roots }
  throw <| IO.userError "TLS: no system root certificates found (set SSL_CERT_FILE)"

def unixNow : IO Int := return (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val

/-- Read plaintext handshake records until one complete message is buffered. Before the
    ServerHello the client has no keys, so its alerts are plaintext. -/
partial def readPlainHs (sock : TCP.Socket.Client) (rbuf : IO.Ref ByteArray) (hs : ByteArray) :
    IO (Nat × ByteArray × ByteArray) := do
  match parseHs hs with
  | some m => return m
  | none =>
    match ← readRecord sock rbuf with
    | .error a => abortWith sock none a "record too long"
    | .ok none => tlsError "connection closed during handshake"
    | .ok (some (22, _, b)) =>
      if let some a := checkPlainFragment 22 b then abortWith sock none a "empty handshake record"
      readPlainHs sock rbuf (hs ++ b)
    | .ok (some (21, _, b)) => tlsError s!"server alert: {alertName (rd8 b 1)}"
    | .ok (some (20, _, b)) =>
      if let some a := checkHsCCS (hs.size != 0) b then
        abortWith sock none a "bad or misplaced change_cipher_spec"
      readPlainHs sock rbuf hs
    | .ok (some (t, _, _)) => abortWith sock none 10 s!"record type {t} before ServerHello"

/-- Read a ServerHello-type message; it must end its record (§5.1: it precedes a key change). -/
def readServerHello (sock : TCP.Socket.Client) (rbuf : IO.Ref ByteArray) :
    IO (ServerHello × ByteArray) := do
  let (ty, body, rest) ← readPlainHs sock rbuf ByteArray.empty
  if ty != 2 then abortWith sock none 10 s!"expected ServerHello, got handshake type {ty}"
  if rest.size != 0 then
    abortWith sock none 10 "ServerHello does not end its record (RFC 8446 §5.1)"
  match Parser.run parseServerHello body with
  | .ok sh => return (sh, body)
  | .error e => abortWith sock none 50 s!"bad ServerHello: {e}"

/-- An ephemeral key for one group: `(group, public share, shared-secret function)`. -/
def mkShare (group : Nat) : IO (Nat × ByteArray × (ByteArray → Option ByteArray)) := do
  let rnd ← IO.getRandomBytes 32
  if group == GROUP_X25519 then
    return (group, X25519.publicKey rnd, x25519Shared rnd)
  else if group == GROUP_SECP256R1 then
    let (d, pub) := EC.p256Keygen rnd
    return (group, pub, EC.p256Shared d)
  else tlsError s!"internal_error: unsupported group 0x{String.ofList (Nat.toDigits 16 group)}"

/-- Open a TLS 1.3 connection to `host:port`.
    The server must present a certificate chain that `X509.validate` accepts against `trust`
    (system roots by default) and a valid CertificateVerify signature, unless `insecure`.
    Protocol decisions: `helloStep` on each ServerHello, `authStep` (`flightStep` plus the
    CertificateRequest) on each message of the
    encrypted flight, `Dir.open` on each protected record, `clientFinalFlight` sealed with
    `Dir.sealAll` for our last flight. -/
def connect (host : String) (port : UInt16 := 443) (trust : Option TrustStore := none)
    (insecure : Bool := false) : IO Conn := do
  let store ← if insecure then pure { roots := [] } else match trust with
    | some t => pure t
    | none => TrustStore.load
  let sock ← tcpConnect host port
  let rbuf ← IO.mkRef ByteArray.empty
  let random ← IO.getRandomBytes 32
  let sid ← IO.getRandomBytes 32
  -- ClientHello 1 (X25519 share; P-256 also advertised)
  let mut (group, pub, sharedOf) ← mkShare GROUP_X25519
  let mut ch := clientHello random sid (group, pub) host
  sendRaw sock (chRecord true ch)
  let mut transcript := ch
  let mut sentCCS := false
  let (sh1, body1) ← readServerHello sock rbuf
  let mut sh := sh1
  let mut shBody := body1
  match helloStep sid group none sh1 with
  | .abort a => abortWith sock none a "ServerHello rejected"
  | .proceed => pure ()
  | .retry g cookie =>
    -- HelloRetryRequest: one retry, with a new share only if the group changed (§4.1.2)
    if g != group then
      let (g', p, f) ← mkShare g
      group := g'; pub := p; sharedOf := f
    transcript := messageHash ch ++ hsMsg 2 body1
    ch := clientHello random sid (group, pub) host cookie
    sendRaw sock compatCCS   -- middlebox-compat CCS (Appendix D.4)
    sentCCS := true
    sendRaw sock (chRecord false ch)
    transcript := transcript ++ ch
    let (sh2, body2) ← readServerHello sock rbuf
    match helloStep sid group (some sh1) sh2 with
    | .proceed => sh := sh2; shBody := body2
    | .abort a => abortWith sock none a "ServerHello after HelloRetryRequest rejected"
    | .retry .. => abortWith sock none 10 "second HelloRetryRequest"
  let some shared := sharedOf sh.keyShare | abortWith sock none 47 "invalid server key share"
  transcript := transcript ++ hsMsg 2 shBody
  let secrets := handshakeSecrets shared transcript
  -- From here on the client has handshake keys: its alerts are protected (`alertRecord`).
  let hsWr := some (Dir.ofSecret secrets.clientHs)
  let now ← unixNow
  let validate : Option (List ByteArray → Except String X509.Cert) :=
    if insecure then none else some (fun certs => X509.validate store.roots certs host now)
  -- Encrypted server flight: EncryptedExtensions, Certificate, CertificateVerify, Finished
  let mut rd := Dir.ofSecret secrets.serverHs
  let mut buf := ByteArray.empty
  let mut af : AuthFlight := { f := { transcript } }
  while af.f.st != .connected do
    match parseHs buf with
    | some (ty, body, rest) =>
      buf := rest
      match authStep secrets.serverHs validate af ty body with
      | .ok a' => af := a'
      | .error (a, msg) => abortWith sock hsWr a msg
    | none =>
      match ← readRecord sock rbuf with
      | .error a => abortWith sock hsWr a "record too long"
      | .ok none => tlsError "connection closed during handshake"
      | .ok (some (20, _, b)) =>
        if let some a := checkHsCCS (buf.size != 0) b then
          abortWith sock hsWr a "bad or misplaced change_cipher_spec"
      | .ok (some (21, _, b)) => tlsError s!"server alert: {alertName (rd8 b 1)}"
      | .ok (some (23, hdr, body)) =>
        match rd.open hdr body with
        | .error a => abortWith sock hsWr a "in handshake record"
        | .ok ((content, ity), rd') =>
          rd := rd'
          if ity == 22 then buf := buf ++ content
          else if ity == 21 then tlsError s!"server alert: {alertName (rd8 content 1)}"
          else abortWith sock hsWr 10 s!"inner type {ity} during handshake"
      | .ok (some (t, _, _)) => abortWith sock hsWr 10 s!"record type {t}"
  -- §5.1: the Finished precedes a key change, so it must end its record
  if buf.size != 0 then
    abortWith sock hsWr 10 "data after the server Finished in the same record (RFC 8446 §5.1)"
  let f := af.f
  -- Client: middlebox-compat CCS (unless already sent), then [empty Certificate,] Finished
  unless sentCCS do sendRaw sock compatCCS
  let some (cfinRec, _) :=
      (Dir.ofSecret secrets.clientHs).sealAll 22 (clientFinalFlight secrets.clientHs af)
    | abortWith sock hsWr 80 "sealing the Finished failed"
  sendRaw sock cfinRec
  let (cAp, sAp) := appSecrets secrets.master f.transcript
  return {
    host, sock, rbuf
    hsbuf := ← IO.mkRef ByteArray.empty
    rd := ← IO.mkRef (Dir.ofSecret sAp)
    wr := ← IO.mkRef (Dir.ofSecret cAp)
    closed := ← IO.mkRef false
    failed := ← IO.mkRef false
    peerCerts := f.certs
    verified := !insecure
    leaf := f.leaf
    group := if group == GROUP_X25519 then "X25519" else "P-256" }

namespace Conn

/-- Protect and send `content` as records of type `ty` of at most 2^14 bytes each: the direction
    is advanced by `Dir.sendStep` inside `modifyGet`, so what is stored is exactly the direction
    after these records. Refused after a fatal error (§6). -/
def sendRecord (c : Conn) (ty : UInt8) (content : ByteArray) : IO Unit := do
  if ← c.failed.get then tlsError "connection failed; nothing more may be sent"
  match ← c.wr.modifyGet (Dir.sendStep ty content) with
  | some r => sendRaw c.sock r
  | none => c.failed.set true; tlsError "sequence numbers exhausted"

def write (c : Conn) (data : ByteArray) : IO Unit := do
  if data.size == 0 then return
  c.sendRecord 23 data

/-- Fail the connection: mark it failed, send `alert` (if any) under the current sending
    direction (`alertRecord`, best effort), throw `msg`. -/
def failWith (c : Conn) (msg : String) (alert : Option Nat) : IO α := do
  let wasFailed ← c.failed.get
  c.failed.set true
  if let some a := alert then
    unless wasFailed do
      match ← c.wr.modifyGet (fun d => match alertRecord (some d) a with
          | some (r, some d') => (some r, d')
          | _ => (none, d)) with
      | some r => try sendRaw c.sock r catch _ => pure ()
      | none => pure ()
  throw <| IO.userError msg

def writeString (c : Conn) (s : String) : IO Unit := c.write s.toUTF8

/-- Handle post-handshake messages (NewSessionTicket, KeyUpdate) through `postHandshake`. -/
partial def handlePostHandshake (c : Conn) : IO Unit := do
  match parseHs (← c.hsbuf.get) with
  | none => pure ()
  | some (ty, body, rest) =>
    c.hsbuf.set rest
    match postHandshake true ty body rest with
    | .ignore => pure ()  -- NewSessionTicket: no resumption support, ignore
    | .keyUpdate requested =>
      c.rd.modify fun d => Dir.ofSecret (nextTrafficSecret d.secret)
      if requested then
        c.sendRecord 22 (hsMsg 24 (u8 0))   -- sent under the old key, then switch (§4.6.3)
        c.wr.modify fun d => Dir.ofSecret (nextTrafficSecret d.secret)
    | .fatal a => c.failWith s!"TLS: {alertName a}: post-handshake message {ty}" (some a)
    handlePostHandshake c

/-- Next chunk of application data; `none` once the peer has sent close_notify.

**Contract** (LeanBrowse relies on it): `read` returns `none` ONLY after a real close_notify (an
authenticated alert record, `readStep` = `closeNotify`, `readOutcome` = `endOfData`;
`Requirements.T9_read_contract`). Every other end of the stream throws: transport EOF without
close_notify (`truncationError`, RFC 8446 §6.1), bad record MAC, a received alert other than
close_notify, a decode error, a too-long record, or any other fatal error; for an error it
detected itself it first sends the alert (`readOutcome`, `alertRecord`). After a throw nothing
more is read or sent. -/
partial def read (c : Conn) : IO (Option ByteArray) := do
  if ← c.closed.get then return none
  if ← c.failed.get then tlsError "connection failed"
  let rr ← try readRecord c.sock c.rbuf catch e => do c.failed.set true; throw e
  let d ← c.rd.get
  let pending := (← c.hsbuf.get).size != 0
  let ev := match rr with
    | .error a => ReadEvent.fatal a
    | .ok r => readStep d pending r
  match readOutcome ev with
  | .deliver content d' =>
    c.rd.set d'
    if content.size == 0 then c.read else return some content
  | .handshake content d' =>
    c.rd.set d'
    c.hsbuf.modify (· ++ content)
    handlePostHandshake c
    c.read
  | .endOfData => c.closed.set true; return none
  | .fail msg alert => c.failWith msg alert

/-- Read until the peer sends close_notify (throws `truncationError` on EOF without it). -/
partial def readAll (c : Conn) (acc : ByteArray := ByteArray.empty) : IO ByteArray := do
  match ← c.read with
  | some d => c.readAll (acc ++ d)
  | none => return acc

/-- Send close_notify (unless the connection failed) and shut the socket down. -/
def close (c : Conn) : IO Unit := do
  unless ← c.failed.get do
    try c.sendRecord 21 (alertBody 0) catch _ => pure ()
  try (c.sock.shutdown).block catch _ => pure ()

end Conn
end LeanTLS
