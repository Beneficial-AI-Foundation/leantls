import Std.Async
import LeanTLS.Messages
import LeanTLS.ExtBlock
import LeanTLS.KeySchedule
import LeanTLS.X25519
import LeanTLS.CT.P256
import LeanTLS.X509
import LeanTLS.Keychain
import Std.Time
/-!
# TLS 1.3 client connection (IO)

The file has two halves.

**Pure core** (first part): every protocol decision the connection makes is a pure function here,
and `LeanTLS/Requirements.lean` states RFC 8446 requirements as theorems about them:
* `Dir.seal` / `Dir.open` — record protection with per-direction 64-bit sequence numbers (§5);
* `helloStep` — what to do with a ServerHello or HelloRetryRequest (§4.1.3, §4.1.4, §4.2);
* `flightStep` — the state machine for the server's encrypted flight, including the
  EncryptedExtensions, Certificate, CertificateVerify and Finished checks (§4.3, §4.4, App. A);
  `authStep` adds the CertificateRequest, and `clientFinalFlight` is what the client sends back
  (an empty Certificate when asked for one, then Finished; §4.3.2, §4.4.2);
* `readStep`, `postHandshake` — records and messages after the handshake (§4.6, §5, §6);
* `readOutcome` — what a read does with each record: return data, return end-of-data (only
  for close_notify), or fail, sending which alert (§6, §6.1);
* `Dir.sendStep` — what every write stores and sends;
* `alertRecord` — the alert record a side sends: fatal level, plaintext only before it has
  handshake keys, sealed afterwards (§6, §6.2);
* `checkHsCCS` — the change_cipher_spec rule during the handshake (§5, §5.1).

**Engine** (second part): the connection itself — the client handshake `clientConnect`, and
`readOp`, `writeOp`, `closeOp`, `keyUpdateOp` (shared with the server) — written once as programs
`Prog α` over an explicit effect interface (send, receive, draw random bytes, clock, connection
state `St`, fail). `LeanTLS/Spec/IOModel.lean` runs these same programs over a pure world (input
stream, output log, random tape) and proves properties of whole connections for every input
stream and random tape (T28–T34).

**IO shell** (last part): `Prog.interp` with socket effects (`socketEffects`); `connect` and
`Conn.*` only build the effects and run the engine. What is trusted there: the socket delivers and
accepts bytes in order, `IO.Ref` holds the state (a `Conn` is used by one task at a time), and
`IO.getRandomBytes` returns uniformly random bytes.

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

/-- A fresh direction for a traffic secret: sequence number 0 (§5.3), AEAD key of `keyLen`
    bytes (`suiteKeyLen` of the negotiated suite: 16 selects AES-128-GCM, 32 ChaCha20-Poly1305,
    `AEAD.sealMsg_gcm`). -/
def Dir.ofSecret (s : ByteArray) (keyLen : Nat) : Dir :=
  { keys := trafficKeys s keyLen, secret := s, seq := 0 }

/-- The direction after a KeyUpdate (§4.6.3, §7.2): the next traffic secret, a fresh key of the
    same length (so the same AEAD), sequence number 0. -/
def Dir.next (d : Dir) : Dir := Dir.ofSecret (nextTrafficSecret d.secret) d.keys.key.size

/-- Sequence numbers are 64-bit and MUST NOT wrap (§5.3): `seq` must stay below this. -/
def seqLimit : Nat := 2 ^ 64

/-- **Key usage limit (RFC 9846 §5.5)**: the most records one sending key protects. "For AES-GCM,
up to 2^24.5 full-size records (about 24 million) may be encrypted under a given set of keys";
"For ChaCha20/Poly1305, the record sequence number would wrap before the safety limit is
reached." One limit, `2^24`, below both, for both suites. The sender updates its key before it
(`writeOp`, `needsKeyUpdate`); `Dir.seal` refuses a record beyond it, so no key ever protects
more (`Requirements.T96_key_usage`). Receiving is not limited (§5.5: "Receiving implementations
SHOULD NOT enforce these limits"): `Dir.open` stops only at `seqLimit`. -/
def keyRecordLimit : Nat := 2 ^ 24

/-- Protect one record with the current sequence number and advance it by one; `none` (terminate)
    once the key has protected `keyRecordLimit` records (§5.5; far below the 64-bit wrap of
    §5.3). -/
def Dir.seal (d : Dir) (ty : UInt8) (content : ByteArray) : Option (ByteArray × Dir) :=
  if d.seq < keyRecordLimit then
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
    the bytes to send together with the direction to store. The engine (`sendSealed`, `closeOp`)
    stores exactly the second component before sending, so the next write continues from the
    advanced sequence number (`Requirements.T2_writes`, `T31_seal_inv`). `none` (direction unchanged) when the 64-bit sequence space would
    be exceeded; the caller then fails the connection. -/
def Dir.sendStep (ty : UInt8) (data : ByteArray) (d : Dir) : Option ByteArray × Dir :=
  match d.sealAll ty data with
  | some (out, d') => (some out, d')
  | none => (none, d)

/-! ## Pure core: alerts (RFC 8446 §6) -/

/-- The names of the alert descriptions of RFC 9846 §6 (`general_error` (117) is new there). -/
def alertName : Nat → String
  | 0 => "close_notify" | 10 => "unexpected_message" | 20 => "bad_record_mac"
  | 22 => "record_overflow" | 40 => "handshake_failure" | 42 => "bad_certificate"
  | 43 => "unsupported_certificate" | 44 => "certificate_revoked" | 45 => "certificate_expired"
  | 46 => "certificate_unknown" | 47 => "illegal_parameter"
  | 48 => "unknown_ca" | 49 => "access_denied" | 50 => "decode_error" | 51 => "decrypt_error"
  | 70 => "protocol_version" | 71 => "insufficient_security" | 80 => "internal_error"
  | 86 => "inappropriate_fallback" | 90 => "user_canceled" | 109 => "missing_extension"
  | 110 => "unsupported_extension" | 112 => "unrecognized_name"
  | 113 => "bad_certificate_status_response" | 115 => "unknown_psk_identity"
  | 116 => "certificate_required" | 117 => "general_error"
  | 120 => "no_application_protocol"
  | n => s!"alert {n}"

/-- The error `Conn.read` throws when the transport ends without close_notify (RFC 8446 §6.1):
    the data received so far may be truncated. -/
def truncationError : String := "TLS: truncated: connection closed without close_notify"

/-- Is this the truncation error of `Conn.read`? -/
def isTruncation (e : IO.Error) : Bool := toString e == truncationError

/-- An alert message (§6): level `warning` (1) for the closure alerts close_notify (RFC 9846
    §6.1: "This alert MUST be sent with AlertLevel=warning") and user_canceled ("This alert
    generally has AlertLevel=warning"), `fatal` (2) for every other description (§6.2: "All the
    alerts listed in Section 6.2 MUST be sent with AlertLevel=fatal"). -/
def alertBody (a : Nat) : ByteArray := u8 (if a = 0 ∨ a = 90 then 1 else 2) ++ u8 a

/-- The plaintext record carrying alert `a`. -/
def plainAlert (a : Nat) : ByteArray := u8 21 ++ be16 0x0303 ++ be16 2 ++ alertBody a

/-- The record carrying alert `a`. `prot = none` while the sender has no traffic key for sending
    yet (before the client processed a ServerHello, before the server sent one): then a plaintext
    alert record. Otherwise the alert is protected under the current sending direction, like every
    other record after the keys change (§5: alerts are "encrypted as specified by the current
    connection state"). Also returns the advanced direction. A user_canceled (90) is always
    followed by a close_notify (RFC 9846 §6.1: "This alert MUST be followed by a "close_notify"").
    LeanTLS itself never decides on user_canceled; the rule holds for every description. -/
def alertRecord (prot : Option Dir) (a : Nat) : Option (ByteArray × Option Dir) :=
  match prot with
  | none => some (if a = 90 then plainAlert a ++ plainAlert 0 else plainAlert a, none)
  | some d =>
    match d.seal 21 (alertBody a) with
    | none => none
    | some (r, d') =>
      if a = 90 then (d'.seal 21 (alertBody 0)).map fun (r2, d'') => (r ++ r2, some d'')
      else some (r, some d')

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
    App. D.5 / RFC 9846 E.5 (`legacy_version` ≤ 0x0300 → `protocol_version`); §4.2.1 (no
    supported_versions means TLS ≤ 1.2: the §4.1.3 downgrade sentinel → `illegal_parameter`,
    otherwise `protocol_version`); RFC 9846 §4.2.3 ("A client which receives a TLS 1.3 Server
    Hello with a legacy_version value not equal to 0x0303 MUST abort the handshake with a
    "protocol_version" alert"); a selected version other than 0x0304 → `illegal_parameter`;
    §4.1.3 (session id echo, cipher suite offered, compression 0 → `illegal_parameter`); §4.2
    (`extCheck`). -/
def checkHelloCommon (sid : ByteArray) (allowed : List Nat) (sh : ServerHello)
    (suites : List Nat := supportedSuites) : Option Nat :=
  if sh.legacyVersion ≤ 0x0300 then some 70
  else if !sh.extTypes.contains 43 then
    let tail := sh.random.extract 24 32
    if tail = downgradeTLS12 ∨ tail = downgradeTLS11 then some 47 else some 70
  else if sh.legacyVersion ≠ 0x0303 then some 70
  else if sh.version ≠ 0x0304 then some 47
  else if sh.sessionIdEcho ≠ sid then some 47
  else if !suites.contains sh.cipherSuite then some 47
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
    HelloRetryRequest already received (if any), `suites` the cipher suites we offered.
    `connect` calls this on every ServerHello. -/
def helloStep (sid : ByteArray) (group : Nat) (hrr : Option ServerHello) (sh : ServerHello)
    (suites : List Nat := supportedSuites) : HelloStep :=
  if sh.isHRR then
    if hrr.isSome then .abort 10                          -- §4.1.4: second HelloRetryRequest
    else match checkHelloCommon sid [43, 51, 44] sh suites with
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
    match checkHelloCommon sid [43, 51] sh suites with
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
0x0303, one byte 0x01. Both sides send exactly this (the engine's `ccsRecord`). -/
def compatCCS : ByteArray := u8 20 ++ be16 0x0303 ++ be16 1 ++ u8 1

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
  /-- The peer sent user_canceled (RFC 9846 §6.1): store the direction and read on. -/
  | userCanceled (d : Dir)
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
          | some (lvl, desc) =>
            if desc = 0 then .closeNotify
            else if desc = 90 then .userCanceled d'
            else .peerAlert lvl desc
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
    (`.fatal a` → alert `a`), never in answer to the peer's alert or EOF; a user_canceled is
    ignored (RFC 9846 §6.1: "Receiving implementations SHOULD continue to read data from the peer
    until a "close_notify" is received"): like an empty record, the read goes on. -/
def readOutcome : ReadEvent → ReadAction
  | .data c d => .deliver c d
  | .handshake c d => .handshake c d
  | .closeNotify => .endOfData
  | .userCanceled d => .deliver ByteArray.empty d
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

/-! ## The connection engine, written once over an explicit effect interface

A connection program `Prog α` is a tree of effects: send bytes, receive bytes, draw random bytes,
read the clock, read or replace the connection state `St`, fail. The client handshake
(`clientConnect`), the server handshake (`Server.serverAccept`) and the operations on an open
connection (`readOp`, `writeOp`, `closeOp`, `keyUpdateOp`) are written once, as `Prog` values.
`Prog.interp` runs a program over any `Effects m`: the binaries use the socket effects of the IO
shell below (`IO` for the client, `Async` for the server), and `LeanTLS/Spec/IOModel.lean` runs
the same programs over a pure world (input stream, output log, random tape) and proves
properties of whole connections (`Requirements` T28–T34). -/

/-- A placeholder direction for a state that has no receiving keys yet (never used to open a
record: the handshake installs real keys before the first protected record is read). -/
def Dir.none : Dir := { keys := { key := .empty, iv := .empty }, secret := .empty, seq := 0 }

/-- Everything a connection remembers between operations: the only mutable state. -/
structure St where
  /-- received bytes not yet consumed as records -/
  rbuf : ByteArray := .empty
  /-- post-handshake handshake bytes not yet consumed as messages -/
  hsbuf : ByteArray := .empty
  /-- receiving direction -/
  rd : Dir := Dir.none
  /-- sending direction; `none` until this side has handshake keys (its alerts are then
  plaintext, `alertRecord`) -/
  wr : Option Dir := none
  /-- close_notify received: reads report end-of-data -/
  closed : Bool := false
  /-- a fatal error happened: nothing more is sent (§6) -/
  failed : Bool := false
  /-- KeyUpdates this side has sent (RFC 9846 §4.7.3: the epoch, 3 + this, stays ≤ 2^48 − 1) -/
  kuSent : Nat := 0
  /-- this side sent a KeyUpdate with update_requested and has not received a KeyUpdate since
  (RFC 9846 §4.7.3: no second update_requested until then) -/
  kuRequested : Bool := false

/-- A connection program (see the section header). `recv ms` gives `none` when `ms` milliseconds
pass without data, `some none` at the end of the stream, `some (some bytes)` otherwise. -/
inductive Prog (α : Type) where
  | pure (a : α)
  | send (b : ByteArray) (k : Prog α)
  /-- best effort: a transport error is ignored (alerts) -/
  | trySend (b : ByteArray) (k : Prog α)
  | recv (ms : Nat) (k : Option (Option ByteArray) → Prog α)
  | random (n : Nat) (k : ByteArray → Prog α)
  | now (k : Int → Prog α)
  | get (k : St → Prog α)
  | set (s : St) (k : Prog α)
  | fail (msg : String)

def Prog.bind : Prog α → (α → Prog β) → Prog β
  | .pure a, f => f a
  | .send b k, f => .send b (k.bind f)
  | .trySend b k, f => .trySend b (k.bind f)
  | .recv ms k, f => .recv ms (fun r => (k r).bind f)
  | .random n k, f => .random n (fun r => (k r).bind f)
  | .now k, f => .now (fun t => (k t).bind f)
  | .get k, f => .get (fun s => (k s).bind f)
  | .set s k, f => .set s (k.bind f)
  | .fail m, _ => .fail m

instance : Monad Prog where
  pure := .pure
  bind := Prog.bind

/-- An implementation of the effects in a monad `m`. -/
structure Effects (m : Type → Type) where
  send : ByteArray → m Unit
  trySend : ByteArray → m Unit
  recv : Nat → m (Option (Option ByteArray))
  random : Nat → m ByteArray
  now : m Int
  get : m St
  set : St → m Unit
  fail : String → m Empty

/-- Run a connection program with the effects `e`. The only interpreter: the socket shells and the
pure model of `Spec/IOModel.lean` (`Model.run_eq_interp`) are instances of it. -/
def Prog.interp [Monad m] (e : Effects m) : Prog α → m α
  | .pure a => Pure.pure a
  | .send b k => do e.send b; k.interp e
  | .trySend b k => do e.trySend b; k.interp e
  | .recv ms k => do let r ← e.recv ms; (k r).interp e
  | .random n k => do let r ← e.random n; (k r).interp e
  | .now k => do let t ← e.now; (k t).interp e
  | .get k => do let s ← e.get; (k s).interp e
  | .set s k => do e.set s; k.interp e
  | .fail msg => do let x ← e.fail msg; nomatch x

namespace Eng

def emit (b : ByteArray) : Prog Unit := .send b (.pure ())
def emitTry (b : ByteArray) : Prog Unit := .trySend b (.pure ())
def recvBytes (ms : Nat) : Prog (Option (Option ByteArray)) := .recv ms .pure
/-- Draw `n` random bytes. -/
def draw (n : Nat) : Prog ByteArray := .random n .pure
def clock : Prog Int := .now .pure
def getSt : Prog St := .get .pure
def setSt (s : St) : Prog Unit := .set s (.pure ())
def modifySt (f : St → St) : Prog Unit := .get fun s => .set (f s) (.pure ())
def abort (msg : String) : Prog α := .fail msg

end Eng
open Eng

/-! ### Records -/

/-- What reading one record gives. -/
inductive RecvRec where
  | record (ty : Nat) (hdr body : ByteArray)
  | eof
  | timeout
  /-- a header `checkRecordLen` refuses: terminate with this alert -/
  | tooLong (alert : Nat)

/-- Split one record off the front of the receive buffer: `none` when more bytes are needed;
`.error a` as soon as a header that `checkRecordLen` refuses is in (§5.1, §5.2). -/
def takeRecord (buf : ByteArray) : Option (Except Nat (Nat × ByteArray × ByteArray) × ByteArray) :=
  if buf.size < 5 then none else
  match checkRecordLen (rd8 buf 0) (rd16 buf 3) with
  | some a => some (.error a, buf)
  | none =>
    if buf.size < 5 + rd16 buf 3 then none
    else some (.ok (rd8 buf 0, buf.extract 0 5, buf.extract 5 (5 + rd16 buf 3)),
      buf.extract (5 + rd16 buf 3) buf.size)

/-- Receives per record: each non-empty receive adds a byte, and a record is at most
5 + 2^14 + 256 bytes, so `readRecord` never runs out of this. -/
def recvFuel : Nat := maxCiphertextLen + 6

/-- One receive that waits at most `ms` milliseconds and, with a deadline `dl` (clock time in
milliseconds), never past it: once the clock has reached `dl` it gives a timeout without receiving
(`Requirements.T33_deadline`). -/
def recvBefore (ms : Nat) : Option Int → Prog (Option (Option ByteArray))
  | none => recvBytes ms
  | some d => do
    let t ← clock
    if d ≤ t then pure none else recvBytes (min ms (d - t).toNat)

/-- Read one raw record `(type, header, body)`, receiving more bytes as needed (`recvBefore ms dl`
for each receive). Both sides read every record through this. -/
def readRecord (ms : Nat) (dl : Option Int) : Nat → Prog RecvRec
  | 0 => pure (.tooLong 80)
  | fuel + 1 => do
    let s ← getSt
    match takeRecord s.rbuf with
    | some (.error a, _) => pure (.tooLong a)
    | some (.ok (ty, hdr, body), rest) => do setSt { s with rbuf := rest }; pure (.record ty hdr body)
    | none => do
      match ← recvBefore ms dl with
      | none => pure .timeout
      | some none => pure .eof
      | some (some d) =>
        if d.size = 0 then pure .eof
        else do
          modifySt fun s => { s with rbuf := s.rbuf ++ d }
          readRecord ms dl fuel

/-- The middlebox-compatibility change_cipher_spec record (Appendix D.4): `compatCCS`. -/
abbrev ccsRecord : ByteArray := compatCCS

/-- `body` as plaintext records of type `ty` (only sent before this side has keys), each carrying
at most 2^14 bytes (§5.1: a handshake message may span records; a second ClientHello with a
large cookie does). -/
def plainRecords (ty ver : Nat) (body : ByteArray) : ByteArray :=
  go (body.size / maxPlaintextLen + 1) 0 .empty
where
  go : Nat → Nat → ByteArray → ByteArray
    | 0, _, acc => acc
    | fuel + 1, off, acc =>
      let n := min maxPlaintextLen (body.size - off)
      let acc := acc ++ (u8 ty ++ be16 ver ++ be16 n ++ body.extract off (off + n))
      if off + n ≥ body.size then acc else go fuel (off + n) acc

/-- The plaintext records carrying a ClientHello: version 0x0301 for the initial one, 0x0303 for
the one after a HelloRetryRequest (§5.1, Appendix D); a ClientHello of more than 2^14 bytes (a
second one with a large cookie) spans several records (`plainRecords`). -/
def chRecord (initial : Bool) (ch : ByteArray) : ByteArray :=
  plainRecords 22 (if initial then 0x0301 else 0x0303) ch

/-! ### Failing, sending, reading, closing -/

/-- Mark the connection failed; if this side detected the error (`alert = some a`) and had not
failed before, send alert `a` once, best effort, as `alertRecord` builds it (plaintext before this
side has keys, sealed under the current sending direction afterwards, which advances). -/
def markFailed (alert : Option Nat) : Prog Unit := do
  let s ← getSt
  match alert, s.failed with
  | some a, false =>
    match alertRecord s.wr a with
    | some (r, wr') => do setSt { s with failed := true, wr := wr' }; emitTry r
    | none => setSt { s with failed := true }
  | _, _ => setSt { s with failed := true }

/-- Fail the connection (`markFailed`) and stop with `msg`. -/
def failConn (alert : Option Nat) (msg : String) : Prog α := do
  markFailed alert
  abort msg

/-- Protect `data` as records of type `ty` of at most 2^14 bytes under the sending direction and
send them; the advanced direction is stored before the bytes are sent (`Dir.sendStep`).
Refused after a failure (§6) and before this side has keys. -/
def sendSealed (ty : UInt8) (data : ByteArray) : Prog Unit := do
  let s ← getSt
  if s.failed then abort "TLS: connection failed; nothing more may be sent" else
  match s.wr with
  | none => failConn none "TLS: no sending keys"
  | some d =>
    match Dir.sendStep ty data d with
    | (some out, d') => do setSt { s with wr := some d' }; emit out
    | (none, _) => failConn none "TLS: sequence numbers exhausted"

/-- **The most KeyUpdates one side sends (RFC 9846 §4.7.3)**: "sending implementations MUST NOT
allow the epoch -- and hence the number of key updates -- to exceed 2^48-1". The application
traffic keys are epoch 3 (epochs 0–2: plaintext, early data, handshake), and every KeyUpdate
sent adds one, so at most `2^48 − 4` KeyUpdates keep the epoch ≤ 2^48 − 1. -/
def maxKeyUpdates : Nat := 2 ^ 48 - 4

/-- `Conn.keyUpdate` on both sides (RFC 9846 §4.7.3): send a KeyUpdate under the current key,
then switch the sending direction to the next generation. Refused once `maxKeyUpdates` were sent
(the epoch limit). update_requested only if no request of ours is outstanding ("Until receiving a
subsequent KeyUpdate from the peer, the sender MUST NOT send another KeyUpdate with
request_update set to "update_requested""); otherwise update_not_requested. -/
def keyUpdateOp (requestPeer : Bool) : Prog Unit := do
  let s ← getSt
  if maxKeyUpdates ≤ s.kuSent then abort "TLS: KeyUpdate limit reached (RFC 9846 §4.7.3)" else
  let req := requestPeer && !s.kuRequested
  sendSealed 22 (hsMsg 24 (u8 (if req then 1 else 0)))
  modifySt fun s => { s with wr := s.wr.map Dir.next, kuSent := s.kuSent + 1,
                             kuRequested := s.kuRequested || req }

/-- Records a write of `n` bytes needs at most (`Dir.sealAll`: `n / 2^14 + 1` pieces). -/
def recordsFor (n : Nat) : Nat := n / maxPlaintextLen + 1

/-- Does a write of `n` bytes under `d` need a KeyUpdate first (RFC 9846 §5.5)? Yes when it would
leave the key with no record to spare below `keyRecordLimit` (one record stays free for a
KeyUpdate, an alert or close_notify). -/
def needsKeyUpdate (d : Dir) (n : Nat) : Bool := keyRecordLimit < d.seq + recordsFor n + 1

/-- `Conn.write` on both sides: application data, in records of at most 2^14 bytes. **Before the
key usage limit** (RFC 9846 §5.5: "Implementations MUST either close the connection or do a key
update as described in Section 4.7.3 prior to reaching these limits") a KeyUpdate
(update_not_requested) is sent first when the write would bring the key to its limit. If the
epoch limit is reached too, no KeyUpdate is possible and the write fails the connection when the
key cannot protect it (`Dir.seal`), which closes it. -/
def writeOp (data : ByteArray) : Prog Unit :=
  if data.size = 0 then pure () else do
    let s ← getSt
    match s.wr with
    | some d =>
      if !s.failed && needsKeyUpdate d data.size && decide (s.kuSent < maxKeyUpdates) then
        keyUpdateOp false
      else pure ()
    | none => pure ()
    sendSealed 23 data

/-- A received KeyUpdate (RFC 9846 §4.7.3): switch the receiving direction to the next
generation (any number of times: "receiving implementations MUST NOT enforce this rule"); our
request, if any, is answered. If the peer asked (`update_requested`), send a KeyUpdate
(`update_not_requested`) under the old sending key and then switch the sending direction
(`keyUpdateOp false`), unless that would exceed the epoch limit: "it MUST NOT send its own
KeyUpdate if that would cause it to exceed these limits and SHOULD instead ignore the
"update_requested" flag". -/
def onKeyUpdate (requested : Bool) : Prog Unit := do
  modifySt fun s => { s with rd := s.rd.next, kuRequested := false }
  let s ← getSt
  if requested && decide (s.kuSent < maxKeyUpdates) then keyUpdateOp false else pure ()

/-- Handle the complete post-handshake messages buffered in `hsbuf` (`postHandshake`): a
NewSessionTicket is ignored (client); a KeyUpdate switches the receiving direction and, if
the peer asked, sends a KeyUpdate under the old sending key and then switches it (§4.6.3). -/
def handlePost (tickets : Bool) : Nat → Prog Unit
  | 0 => pure ()
  | fuel + 1 => do
    let s ← getSt
    match parseHs s.hsbuf with
    | none => pure ()
    | some (ty, body, rest) => do
      setSt { s with hsbuf := rest }
      match postHandshake tickets ty body rest with
      | .ignore => handlePost tickets fuel
      | .keyUpdate req => do
        onKeyUpdate req
        handlePost tickets fuel
      | .fatal a => failConn (some a) s!"TLS: {alertName a}: post-handshake message {ty}"

/-- What one read gives. -/
inductive ReadRes where
  | data (d : ByteArray)
  /-- the peer sent close_notify -/
  | eod
  /-- no data within the wait (server reads only) -/
  | timeout

/-- Records without application data one read accepts before it fails. -/
def readFuel : Nat := 2 ^ 20

/-- `Conn.read` on both sides. Each record is classified by `readStep` and the action is
`readOutcome`'s: data is returned, post-handshake messages are handled, close_notify gives
end-of-data, everything else fails the connection (sending the alert this side decided). -/
def readLoop (tickets : Bool) (ms : Nat) (dl : Option Int) : Nat → Prog ReadRes
  | 0 => failConn (some 10) "TLS: too many records without application data"
  | fuel + 1 => do
    let s ← getSt
    if s.failed then abort "TLS: connection failed" else
    if s.closed then pure .eod else do
    let rr ← readRecord ms dl recvFuel
    let s ← getSt
    let ev := match rr with
      | .tooLong a => ReadEvent.fatal a
      | .record ty hdr body => readStep s.rd (s.hsbuf.size != 0) (some (ty, hdr, body))
      | _ => readStep s.rd (s.hsbuf.size != 0) none
    match rr with
    | .timeout => pure .timeout
    | _ =>
      match readOutcome ev with
      | .deliver c d' => do
        setSt { s with rd := d' }
        if c.size = 0 then readLoop tickets ms dl fuel else pure (.data c)
      | .handshake c d' => do
        setSt { s with rd := d', hsbuf := s.hsbuf ++ c }
        handlePost tickets (s.hsbuf.size + c.size + 1)
        readLoop tickets ms dl fuel
      | .endOfData => do setSt { s with closed := true }; pure .eod
      | .fail msg alert => failConn alert msg

/-- `ms`: the wait for each receive; `total`: an optional limit for the whole read (a deadline
`total` milliseconds after the read starts). -/
def readOp (tickets : Bool) (ms : Nat) (total : Option Nat) : Prog ReadRes :=
  match total with
  | none => readLoop tickets ms none readFuel
  | some T => do
    let t ← clock
    readLoop tickets ms (some (t + T)) readFuel

/-- `Conn.close` on both sides: send close_notify (§6.1) unless the connection failed (best
effort). -/
def closeOp : Prog Unit := do
  let s ← getSt
  if s.failed then pure () else
  match s.wr with
  | none => pure ()
  | some d =>
    match Dir.sendStep 21 (alertBody 0) d with
    | (some out, d') => do setSt { s with wr := some d' }; emitTry out
    | (none, _) => setSt { s with failed := true }

/-! ### Client handshake -/

/-- Abort with alert `a` (`failConn`), message `"TLS: <alert name>: msg"`. -/
def clientAbort (a : Nat) (msg : String) : Prog α := failConn (some a) s!"TLS: {alertName a}: {msg}"

/-- Records a handshake loop reads at most (fragmented messages, CCS). -/
def hsFuel : Nat := 2 ^ 22

/-- Read plaintext handshake records until one complete message is buffered (before the
ServerHello is processed: the client has no keys, its alerts are plaintext). -/
def readPlainHs (ms : Nat) (dl : Int) : Nat → ByteArray → Prog (Nat × ByteArray × ByteArray)
  | 0, _ => clientAbort 10 "too many records before the ServerHello"
  | fuel + 1, hs =>
    match parseHs hs with
    | some m => pure m
    | none => do
      match ← readRecord ms (some dl) recvFuel with
      | .tooLong a => clientAbort a "record too long"
      | .timeout => failConn none "TLS: handshake timed out"
      | .record 22 _ b =>
        match checkPlainFragment 22 b with
        | some a => clientAbort a "empty handshake record"
        | none => readPlainHs ms dl fuel (hs ++ b)
      | .record 21 _ b => failConn none s!"TLS: server alert: {alertName (rd8 b 1)}"
      | .record 20 _ b =>
        match checkHsCCS (hs.size != 0) b with
        | some a => clientAbort a "bad or misplaced change_cipher_spec"
        | none => readPlainHs ms dl fuel hs
      | .record t _ _ => clientAbort 10 s!"record type {t} before ServerHello"
      | _ => failConn none "TLS: connection closed during handshake"

/-- Read a ServerHello-type message; it must end its record (§5.1: it precedes a key change). -/
def readServerHello (ms : Nat) (dl : Int) : Prog (ServerHello × ByteArray) := do
  let (ty, body, rest) ← readPlainHs ms dl hsFuel .empty
  if ty ≠ 2 then clientAbort 10 s!"expected ServerHello, got handshake type {ty}" else
  if rest.size ≠ 0 then clientAbort 10 "ServerHello does not end its record (RFC 8446 §5.1)" else
  match Parser.run parseServerHello body with
  | .ok sh => pure (sh, body)
  | .error e => clientAbort 50 s!"bad ServerHello: {e}"

/-- The ephemeral key share for `group` made from 32 private random bytes: the public value sent
in key_share, and the function computing the shared secret from the peer's share. (Called only
with X25519 or P-256: `helloStep` retries only with those.) Both run on fixed-width digits:
`X25519.x25519` and `EC.p256PublicCT` / `EC.p256SharedCT`, which equal the `Nat` definitions
(`X25519.x25519_eq_nat`, `EC.p256PublicCT_eq`, `EC.p256SharedCT_eq`, `keyShare_p256`). -/
def keyShare (group : Nat) (priv : ByteArray) : ByteArray × (ByteArray → Option ByteArray) :=
  if group = GROUP_X25519 then (X25519.publicKey priv, x25519Shared priv)
  else (EC.p256PublicCT priv, EC.p256SharedCT priv)

/-- **The P-256 key share and shared secret are the digit code's** (`EC.p256PublicCT`,
`EC.p256SharedCT`, `CT.p256PublicCT_def`); a change back to the `Nat` functions breaks this. -/
theorem keyShare_def (group : Nat) (priv : ByteArray) (h : group ≠ GROUP_X25519) :
    keyShare group priv = (EC.p256PublicCT priv, EC.p256SharedCT priv) := by
  unfold keyShare
  rw [if_neg h]

/-- The secp256r1 key share is `p256Keygen`'s public key and `p256Shared` with its scalar. -/
theorem keyShare_p256 (group : Nat) (priv : ByteArray) (h : group ≠ GROUP_X25519) :
    keyShare group priv = ((EC.p256Keygen priv).2, EC.p256Shared (EC.p256Keygen priv).1) := by
  unfold keyShare
  rw [if_neg h, EC.p256PublicCT_eq]
  congr 1
  funext peer
  exact EC.p256SharedCT_eq priv peer

/-- Read the server's encrypted flight (`authStep` on every message: `flightStep` plus the
CertificateRequest; every record opened with the stored receiving direction) until its Finished,
which must end its record (§5.1). -/
def flightLoop (ms : Nat) (dl : Int) (serverHs : ByteArray)
    (validate : Option (List ByteArray → Except String X509.Cert)) :
    Nat → ByteArray → AuthFlight → Prog AuthFlight
  | 0, _, _ => clientAbort 10 "server flight too long"
  | fuel + 1, buf, f =>
    if f.f.st = .connected then
      if buf.size ≠ 0 then
        clientAbort 10 "data after the server Finished in the same record (RFC 8446 §5.1)"
      else pure f
    else match parseHs buf with
    | some (ty, body, rest) =>
      match authStep serverHs validate f ty body with
      | .ok f' => flightLoop ms dl serverHs validate fuel rest f'
      | .error (a, msg) => clientAbort a msg
    | none => do
      match ← readRecord ms (some dl) recvFuel with
      | .tooLong a => clientAbort a "record too long"
      | .timeout => failConn none "TLS: handshake timed out"
      | .record 20 _ b =>
        match checkHsCCS (buf.size != 0) b with
        | some a => clientAbort a "bad or misplaced change_cipher_spec"
        | none => flightLoop ms dl serverHs validate fuel buf f
      | .record 21 _ b => failConn none s!"TLS: server alert: {alertName (rd8 b 1)}"
      | .record 23 hdr body => do
        let s ← getSt
        match s.rd.open hdr body with
        | .error a => clientAbort a "in handshake record"
        | .ok ((content, ity), rd') => do
          setSt { s with rd := rd' }
          if ity = 22 then flightLoop ms dl serverHs validate fuel (buf ++ content) f
          else if ity = 21 then failConn none s!"TLS: server alert: {alertName (rd8 content 1)}"
          else clientAbort 10 s!"inner type {ity} during handshake"
      | .record t _ _ => clientAbort 10 s!"record type {t}"
      | _ => failConn none "TLS: connection closed during handshake"

/-- What `connect` learns. -/
structure ClientInfo where
  certs : List ByteArray
  leaf : Option X509.Cert
  group : Nat
  /-- the cipher suite the ServerHello selected (one we offered, `helloStep`) -/
  suite : Nat

/-- After the (last) ServerHello: derive the handshake keys, send the compatibility CCS unless
already sent (Appendix D.4), install the handshake keys, read and check the server's flight, send
the client's last flight (`clientFinalFlight`: an empty Certificate if the server sent a
CertificateRequest, then Finished) under the client handshake key, then install the application
keys (from the transcript through the server Finished, §7.1). The suite the ServerHello selected
(`helloStep` accepts only one we offered) fixes the AEAD key length (`suiteKeyLen`: 16 bytes for
TLS_AES_128_GCM_SHA256, 32 for TLS_CHACHA20_POLY1305_SHA256) of every direction. -/
def clientKeys (host : String) (roots : List X509.Cert) (insecure : Bool) (ms : Nat) (dl : Int) (group : Nat)
    (sharedOf : ByteArray → Option ByteArray) (transcript : ByteArray) (sentCCS : Bool)
    (sh : ServerHello) (shBody : ByteArray) : Prog ClientInfo :=
  match sharedOf sh.keyShare with
  | none => clientAbort 47 "invalid server key share"
  | some shared => do
    let transcript := transcript ++ hsMsg 2 shBody
    let secrets := handshakeSecrets shared transcript
    let keyLen := suiteKeyLen sh.cipherSuite
    if !sentCCS then emit ccsRecord
    modifySt fun s => { s with rd := Dir.ofSecret secrets.serverHs keyLen,
                               wr := some (Dir.ofSecret secrets.clientHs keyLen) }
    let now ← clock
    let validate : Option (List ByteArray → Except String X509.Cert) :=
      if insecure then none else some (fun certs => X509.validate roots certs host (now / 1000))
    let a ← flightLoop ms dl secrets.serverHs validate hsFuel .empty { f := { transcript } }
    sendSealed 22 (clientFinalFlight secrets.clientHs a)
    modifySt fun s => { s with rd := Dir.ofSecret (appSecrets secrets.master a.f.transcript).2 keyLen,
                               wr := some (Dir.ofSecret (appSecrets secrets.master a.f.transcript).1 keyLen) }
    pure { certs := a.f.certs, leaf := a.f.leaf, group, suite := sh.cipherSuite }

/-- After a HelloRetryRequest for group `g` with `cookie` (`helloStep` = `retry`): a new key
share only if the group changed, the second ClientHello with the same random and session id
(§4.1.2) and the same cipher suites `suites`, preceded by the compatibility CCS. -/
def clientRetry (host : String) (roots : List X509.Cert) (insecure : Bool) (ms : Nat) (dl : Int)
    (random sid ch : ByteArray)
    (share : ByteArray × (ByteArray → Option ByteArray)) (sh1 : ServerHello) (body1 : ByteArray)
    (g : Nat) (cookie : Option ByteArray) (suites : List Nat) : Prog ClientInfo := do
  let (group, share) ← if g = GROUP_X25519 then pure (GROUP_X25519, share) else do
    let priv ← draw 32
    pure (g, keyShare g priv)
  emit ccsRecord
  emit (chRecord false (clientHello random sid (group, share.1) host cookie suites))
  let (sh2, body2) ← readServerHello ms dl
  match helloStep sid group (some sh1) sh2 suites with
  | .proceed =>
    clientKeys host roots insecure ms dl group share.2
      (messageHash ch ++ hsMsg 2 body1 ++ clientHello random sid (group, share.1) host cookie suites) true sh2 body2
  | .abort a => clientAbort a "ServerHello after HelloRetryRequest rejected"
  | .retry .. => clientAbort 10 "second HelloRetryRequest"

/-- The first ClientHello (X25519 share; P-256 also offered; cipher suites `suites`) and what
follows it. -/
def clientHello1 (host : String) (roots : List X509.Cert) (insecure : Bool) (ms : Nat) (dl : Int)
    (random sid : ByteArray) (share : ByteArray × (ByteArray → Option ByteArray)) (suites : List Nat) :
    Prog ClientInfo := do
  emit (chRecord true (clientHello random sid (GROUP_X25519, share.1) host none suites))
  let (sh1, body1) ← readServerHello ms dl
  match helloStep sid GROUP_X25519 none sh1 suites with
  | .abort a => clientAbort a "ServerHello rejected"
  | .proceed =>
    clientKeys host roots insecure ms dl GROUP_X25519 share.2
      (clientHello random sid (GROUP_X25519, share.1) host none suites) false sh1 body1
  | .retry g cookie =>
    clientRetry host roots insecure ms dl random sid (clientHello random sid (GROUP_X25519, share.1) host none suites)
      share sh1 body1 g cookie suites

/-- The handshake after its start time is known (deadline `dl`): client random, session id and
the X25519 private key are 32 fresh random bytes each, then `clientHello1`. -/
def clientStart (host : String) (roots : List X509.Cert) (insecure : Bool) (ms : Nat) (dl : Int)
    (suites : List Nat) : Prog ClientInfo := do
  let random ← draw 32
  let sid ← draw 32
  let priv ← draw 32
  clientHello1 host roots insecure ms dl random sid (keyShare GROUP_X25519 priv) suites

/-- **The client handshake.** A fresh state (nothing is carried over from another connection);
client random, session id and the X25519 private key are 32 fresh random bytes each; then
`clientHello1`. The server's chain is checked by `X509.validate roots · host now` unless
`insecure`. Every receive waits at most `ms` milliseconds and the whole handshake must finish
within `total` milliseconds of its start (clock in milliseconds). `suites`: the cipher suites
offered, in order. Returns after the client Finished is sent, with the application keys
installed. -/
def clientConnect (host : String) (roots : List X509.Cert) (insecure : Bool) (ms total : Nat)
    (suites : List Nat) : Prog ClientInfo := do
  setSt {}
  let t0 ← clock
  clientStart host roots insecure ms (t0 + total) suites

/-! ## IO shell

Sockets, the state reference and the OS random generator: the effects `Prog.interp` runs the
engine with. Every function below runs an engine program (`Requirements.T28_engine`). -/

structure Conn where
  host : String
  sock : TCP.Socket.Client
  /-- the longest wait of one receive, and of one `read` in total (milliseconds) -/
  timeoutMs : Nat
  /-- the connection state the engine reads and writes -/
  st : IO.Ref St
  /-- DER certificates the server presented (leaf first). -/
  peerCerts : List ByteArray
  /-- Chain validated against the trust store, hostname matched, CertificateVerify checked. -/
  verified : Bool
  leaf : Option X509.Cert
  /-- Key-exchange group used. -/
  group : String
  /-- Negotiated cipher suite (TLS_CHACHA20_POLY1305_SHA256 or TLS_AES_128_GCM_SHA256). -/
  cipherSuite : Nat

def tlsError (msg : String) : IO α := throw <| IO.userError s!"TLS: {msg}"

def sendRaw (sock : TCP.Socket.Client) (b : ByteArray) : IO Unit := (sock.send b).block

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

/-- The roots among DER certificates: those that `X509.parse` refuses are left out (they could not
be used as anchors). -/
def TrustStore.ofDer (ders : List ByteArray) : TrustStore :=
  { roots := ders.filterMap fun d => (X509.parse d).toOption }

/-- Load roots from the first of `files` that exists and holds at least one usable certificate. A
file that is not valid strict PEM (`X509.pemCertsE`) is an error, not skipped. -/
def TrustStore.fromFiles (files : List String) : IO (Option TrustStore) := do
  for f in files do
    if ← System.FilePath.pathExists f then
      let ders ← match X509.pemCertsE (← IO.FS.readFile f) with
        | .ok ds => pure ds
        | .error e => throw <| IO.userError s!"TLS: {f}: {e}"
      let store := TrustStore.ofDer ders
      unless store.roots.isEmpty do return some store
  return none

/-- Load the trusted roots: from `$SSL_CERT_FILE` if it names a file with a usable certificate;
otherwise on macOS the roots the system trusts (`Keychain.systemRoots`), and elsewhere, or if this
macOS has no such keychain, the first of the usual bundle files. If the macOS roots or trust
settings cannot be read that is an error: the bundle file would ignore the roots that the user
distrusts. -/
def TrustStore.load : IO TrustStore := do
  if let some store ← TrustStore.fromFiles (← IO.getEnv "SSL_CERT_FILE").toList then return store
  if System.Platform.isOSX && (← Keychain.rootsPath.pathExists) then
    let ders ← try Keychain.systemRoots catch e =>
      throw <| IO.userError s!"TLS: cannot read the macOS system roots (set SSL_CERT_FILE to use a PEM file): {e}"
    let store := TrustStore.ofDer ders
    unless store.roots.isEmpty do return store
    throw <| IO.userError "TLS: no trusted macOS system roots found (set SSL_CERT_FILE to use a PEM file)"
  if let some store ← TrustStore.fromFiles
    ["/etc/ssl/cert.pem", "/etc/ssl/certs/ca-certificates.crt", "/etc/pki/tls/certs/ca-bundle.crt",
     "/etc/ssl/ca-bundle.pem", "/usr/local/etc/openssl/cert.pem", "/opt/homebrew/etc/openssl@3/cert.pem"]
    then return store
  throw <| IO.userError "TLS: no system root certificates found (set SSL_CERT_FILE)"

def unixNow : IO Int := return (← Std.Time.Timestamp.now).toSecondsSinceUnixEpoch.val

/-- The engine's clock: Unix time in milliseconds. -/
def unixMs : IO Int := return (← Std.Time.Timestamp.now).toMillisecondsSinceUnixEpoch.val

/-- One receive of at most 16 KiB that waits at most `ms` milliseconds: `none` on timeout. -/
def recvWithin (sock : TCP.Socket.Client) (ms : Nat) : IO (Option (Option ByteArray)) :=
  (do
    let sl ← Sleep.mk (Std.Time.Millisecond.Offset.ofNat ms)
    Selectable.one #[.case (sock.recvSelector 16384) (fun d => pure (some d)),
                     .case sl.selector (fun _ => pure none)]).block

/-- The client's effects: a TCP socket, the state reference, the OS random generator
(`IO.getRandomBytes`, the one trusted randomness primitive), the system clock. A receive error
marks the connection failed. -/
def socketEffects (sock : TCP.Socket.Client) (st : IO.Ref St) : Effects IO where
  send b := sendRaw sock b
  trySend b := try sendRaw sock b catch _ => pure ()
  recv ms := do
    try recvWithin sock ms
    catch e => do st.modify fun s => { s with failed := true }; throw e
  random n := IO.getRandomBytes n.toUSize
  now := unixMs
  get := st.get
  set := st.set
  fail msg := throw <| IO.userError msg

/-- Open a TLS 1.3 connection to `host:port`: runs `clientConnect` on a new socket. The server must
present a certificate chain that `X509.validate` accepts against `trust` (system roots by default)
and a valid CertificateVerify signature, unless `insecure`. The handshake must finish within
`handshakeMs`; afterwards each `read` fails after `timeoutMs` without data. `suites`: the cipher
suites to offer, in order (`offeredSuites`: unsupported ones are dropped; by default
ChaCha20-Poly1305, then AES-128-GCM). -/
def connect (host : String) (port : UInt16 := 443) (trust : Option TrustStore := none)
    (insecure : Bool := false) (timeoutMs : Nat := 30000) (handshakeMs : Nat := 30000)
    (suites : List Nat := supportedSuites) : IO Conn := do
  let store ← if insecure then pure { roots := [] } else match trust with
    | some t => pure t
    | none => TrustStore.load
  let sock ← tcpConnect host port
  let st ← IO.mkRef ({} : St)
  let info ← (clientConnect host store.roots insecure timeoutMs handshakeMs (offeredSuites suites)).interp
    (socketEffects sock st)
  return { host, sock, timeoutMs, st, peerCerts := info.certs, verified := !insecure, leaf := info.leaf
           group := if info.group == GROUP_X25519 then "X25519" else "P-256"
           cipherSuite := info.suite }

namespace Conn

def effects (c : Conn) : Effects IO := socketEffects c.sock c.st

/-- Send application data (`writeOp`). -/
def write (c : Conn) (data : ByteArray) : IO Unit := (writeOp data).interp c.effects

def writeString (c : Conn) (s : String) : IO Unit := c.write s.toUTF8

/-- Next chunk of application data; `none` once the peer has sent close_notify.

**Contract** (LeanBrowse relies on it): `read` returns `none` ONLY after a real close_notify
(`readOp` returns `eod` only then: `Requirements.T33_deadline`, `Model.readLoop_eod`). Every other end of the stream
throws: transport EOF without close_notify (`truncationError`, RFC 8446 §6.1), bad record MAC, a
received alert other than close_notify, a decode error, a too-long record, or any other fatal
error; for an error it detected itself it first sends the alert. After a throw nothing more is
read or sent. -/
def read (c : Conn) : IO (Option ByteArray) := do
  match ← (readOp true c.timeoutMs (some c.timeoutMs)).interp c.effects with
  | .data d => return some d
  | .eod => return none
  | .timeout => tlsError s!"read timed out after {c.timeoutMs} ms"

/-- Read until the peer sends close_notify (throws `truncationError` on EOF without it). -/
partial def readAll (c : Conn) (acc : ByteArray := ByteArray.empty) : IO ByteArray := do
  match ← c.read with
  | some d => c.readAll (acc ++ d)
  | none => return acc

/-- Send a KeyUpdate (`keyUpdateOp`; `requestPeer`: ask the server to update its keys too). -/
def keyUpdate (c : Conn) (requestPeer : Bool := false) : IO Unit := (keyUpdateOp requestPeer).interp c.effects

/-- Send close_notify unless the connection failed (`closeOp`), then shut the socket down. -/
def close (c : Conn) : IO Unit := do
  closeOp.interp c.effects
  try (c.sock.shutdown).block catch _ => pure ()

end Conn
end LeanTLS
