import LeanTLS.Requirements
import LeanTLS.Requirements.Srv
import LeanTLS.Requirements.Engine
import LeanTLS.Spec.ReadKeys
import LeanTLS.Spec.PrivKeyProps
/-!
# RFC 9846 requirements T93–T103: what changed from RFC 8446

RFC 9846 obsoletes RFC 8446. Its section 1.2 lists the changes; `docs/rfc9846-musts.csv` lists
every MUST of 9846 with its section and marks the rows that are new or changed. This file proves
the new and changed rows LeanTLS implements (same conventions as `LeanTLS/Requirements.lean`:
each `T<n>` quotes the RFC sentences, says what is proved and about which function the connection
code calls). Section numbers here are RFC 9846's (§4.1 is the new Transcript Hash section, so
8446's §4.1.x is 9846's §4.2.x, 8446's §4.2.x is §4.3.x, 4.3 → 4.4, 4.4.x → 4.5.x, 4.5 → 4.6,
4.6.x → 4.7.x).

All proofs are kernel-checked; no `native_decide`, no `sorry`, no new axioms.
-/
namespace LeanTLS.Requirements
open LeanTLS TLS13 Record

open Model in
/-- **T93 — key shares are never reused (RFC 9846 §4.3.8).** "Clients and Servers MUST NOT reuse
a key share for multiple connections." "Because [RFC8446] permitted reuse, receiving
implementations MUST permit reuse by the peer in order to prevent interoperability issues."

Proved: the client's first key share is computed from the 32-byte tape segment at `pos + 64`,
a draw recorded in the world (after the random and the session id); the server's key share
(`Server.serverKeys`) is computed from the 32-byte segment drawn at the current position; every
draw is a fresh segment of the tape, disjoint from every other draw of the same run, and a
sequence of connections run on one world draws disjoint segments (T30, applied to the programs
one after another). Nothing is kept between connections: the client and server handshakes give the
same result from any starting state (T28), so no private key of an earlier connection can be used
again, and no share received earlier can be remembered to refuse a repeated one (the receiver
permits reuse). The tape being uniformly random is the trusted `IO.getRandomBytes` (README). -/
theorem T93_key_shares (host : String) (roots : List X509.Cert) (ins : Bool) (ms total : Nat)
    (su : List Nat) (w : World) (s : St) (pick : Option String → List Server.Identity)
    (ident : Server.Identity) (ch : ClientHello) (pre : ByteArray) (ccs : Bool) (group : Nat)
    (peer : ByteArray) (alpn : Bool) (suite : Nat) :
    (∃ rest ds, (run (clientConnect host roots ins ms total su) w).2.out =
      w.out ++ chRecord true (clientHello (seg w.tape w.pos 32) (seg w.tape (w.pos + 32) 32)
        (GROUP_X25519, (keyShare GROUP_X25519 (seg w.tape (w.pos + 32 + 32) 32)).1) host none su) :: rest ∧
      (run (clientConnect host roots ins ms total su) w).2.draws =
        w.draws ++ [(w.pos, 32), (w.pos + 32, 32), (w.pos + 32 + 32, 32)] ++ ds) ∧
    run (Server.serverKeys ident ms ch pre ccs group peer alpn suite) w =
      run (match (keyShare group (seg w.tape w.pos 32)).2 peer with
        | none => Server.sFail (some 47) "invalid key share"
        | some shared => Server.serverFinish ident ms ch pre ccs group
            (keyShare group (seg w.tape w.pos 32)).1 shared alpn suite)
        { w with pos := w.pos + 32, draws := w.draws ++ [(w.pos, 32)] } ∧
    run (clientConnect host roots ins ms total su) { w with st := s } =
      run (clientConnect host roots ins ms total su) w ∧
    run (Server.serverAccept pick ms) { w with st := s } = run (Server.serverAccept pick ms) w := by
  refine ⟨clientConnect_first host roots ins ms total su w, rfl, ?_, ?_⟩
  · rw [clientConnect_eq, run_setSt_bind, run_setSt_bind]
  · rw [show Server.serverAccept pick ms = (Eng.setSt {} >>= fun _ => _) from rfl, run_setSt_bind,
      run_setSt_bind]

/-- **T94 — only TLS 1.3 is negotiated; legacy_version must be 0x0303 (RFC 9846 §4.2.2, §4.2.3,
Appendix E.5).** "A server which receives a legacy_version value not equal to 0x0303 MUST abort
the handshake with a "protocol_version" alert." "A client which receives a TLS 1.3 ServerHello
with a legacy_version value not equal to 0x0303 MUST abort the handshake with a
"protocol_version" alert." "SSL 2.0, SSL 3.0, TLS 1.0, and TLS 1.1 ... MUST NOT be negotiated for
any reason." "Implementations receiving Hello messages with other version numbers MUST abort the
handshake as described in Section 4.2.2 and Section 4.2.3."

Proved: the client (`checkHelloCommon`, which `helloStep` runs on every ServerHello and
HelloRetryRequest) goes on only with legacy_version 0x0303, supported_versions present and
selecting 0x0304; a ServerHello with supported_versions and another legacy_version is refused
with `protocol_version`. The server (`serverChoice`, which `Server.accept` runs) refuses every
ClientHello whose legacy_version is not 0x0303 with `protocol_version`, and accepts only a
ClientHello with legacy_version 0x0303 offering 0x0304 in supported_versions. The client offers
only 0x0304 (T22: supported_versions = [0x0304], legacy_version 0x0303). -/
theorem T94_versions (sid : ByteArray) (allowed suites : List Nat) (sh : ServerHello)
    (ch : ClientHello) (scheme : Nat) :
    (checkHelloCommon sid allowed sh suites = none →
      sh.legacyVersion = 0x0303 ∧ 43 ∈ sh.extTypes ∧ sh.version = 0x0304) ∧
    (43 ∈ sh.extTypes → sh.legacyVersion ≠ 0x0303 → checkHelloCommon sid allowed sh suites = some 70) ∧
    (ch.legacyVersion ≠ 0x0303 → serverChoice ch scheme = .alert 70) ∧
    (∀ g k sc alpn, serverChoice ch scheme = .accept g k sc alpn →
      ch.legacyVersion = 0x0303 ∧ 0x0304 ∈ ch.versions) := by
  refine ⟨fun h => (checkHelloCommon_none sid allowed sh suites h).elim fun a b => ⟨a, b.1, b.2.1⟩,
    fun h43 hv => ?_, fun hv => ?_,
    fun g k sc alpn h => ?_⟩
  · unfold checkHelloCommon
    by_cases h1 : sh.legacyVersion ≤ 0x0300
    · simp [h1]
    · simp [h1, h43, hv]
  · simp [serverChoice, checkClientHello, hv]
  · have h23 := T23_server_accepts ch scheme g k sc alpn h
    exact ⟨h23.2.2.2.2.2.2.2.1, h23.1⟩

open Model in
/-- **T95 — NewSessionTicket is ignored (RFC 9846 §4.7.1).** "Clients which receive a
NewSessionTicket message but do not support resumption MUST silently ignore this message."

Proved: LeanTLS does not support resumption; the client's reads run `handlePost true`
(`Conn.read`: `readOp true`), for which `postHandshake true 4` is `ignore` whatever the body;
`handlePost` then only takes the message out of the buffer and goes on: no state change, nothing
sent, no alert. -/
theorem T95_new_session_ticket (body rest : ByteArray) (k : Nat) (w : World)
    (hp : parseHs w.st.hsbuf = some (4, body, rest)) :
    postHandshake true 4 body rest = .ignore ∧
    run (handlePost true (k + 1)) w = run (handlePost true k) { w with st := { w.st with hsbuf := rest } } := by
  have h4 : postHandshake true 4 body rest = .ignore := by simp [postHandshake]
  refine ⟨h4, ?_⟩
  simp only [handlePost, run_getSt_bind, hp, run_setSt_bind, h4]

open Model in
/-- **T96 — key usage limits (RFC 9846 §5.5).** "For AES-GCM, up to 2^24.5 full-size records
(about 24 million) may be encrypted under a given set of keys"; "For ChaCha20/Poly1305, the record
sequence number would wrap before the safety limit is reached."; "Implementations MUST either
close the connection or do a key update as described in Section 4.7.3 prior to reaching these
limits."

Proved: one limit for both suites, `keyRecordLimit = 2^24` records per key, below 2^24.5
(`keyRecordLimit^2 ≤ 2^49`) and below the 2^64 sequence-number wrap. The sending invariant
`SealInv` (T31) now also says that **every traffic secret protected at most `keyRecordLimit`
records**, and every operation on an open connection (write, KeyUpdate, close, read with its
KeyUpdate answers, failure with its alert) preserves it. `writeOp` sends a KeyUpdate first
whenever the write would bring the key to its limit (`needsKeyUpdate`) and the epoch limit
allows (T97); if a key is at its limit, sealing refuses and the connection fails, which closes
it (T2: `Dir.seal` is `none` exactly from `keyRecordLimit` on). -/
theorem T96_key_usage (pre : ByteArray) (w : World) (h : SealInv pre w) (data : ByteArray)
    (req t : Bool) (ms : Nat) (total : Option Nat) (a : Option Nat) (d : Dir) (ty : UInt8) (c : ByteArray) :
    (∃ (kl : Nat) (es : List (ByteArray × List (UInt8 × ByteArray))) (sec : ByteArray) (m : List (UInt8 × ByteArray)),
      flat w.out = pre ++ epochBytes kl (es ++ [(sec, m)]) ∧
      ∀ e ∈ es ++ [(sec, m)], e.2.length ≤ keyRecordLimit) ∧
    SealInv pre (run (writeOp data) w).2 ∧ SealInv pre (run (keyUpdateOp req) w).2 ∧
    SealInv pre (run closeOp w).2 ∧ SealInv pre (run (readOp t ms total) w).2 ∧
    SealInv pre (run (markFailed a) w).2 ∧
    (d.seal ty c = none ↔ keyRecordLimit ≤ d.seq) ∧
    keyRecordLimit * keyRecordLimit ≤ 2 ^ 49 ∧ keyRecordLimit < 2 ^ 64 ∧
    (w.st.wr = some d → w.st.failed = false → data.size ≠ 0 → needsKeyUpdate d data.size = true →
      w.st.kuSent < maxKeyUpdates →
      run (writeOp data) w = run (keyUpdateOp false >>= fun _ => sendSealed 23 data) w) ∧
    (w.st.wr = some d → needsKeyUpdate d data.size = false →
      run (writeOp data) w = run (if data.size = 0 then pure () else sendSealed 23 data) w) ∧
    needsKeyUpdate d data.size = decide (keyRecordLimit < d.seq + (data.size / 16384 + 1) + 1) := by
  have h' : SealInv pre w := h
  obtain ⟨kl, es, sec, m, -, hout, -, hlen⟩ := h
  refine ⟨⟨kl, es, sec, m, hout, hlen⟩, writeOp_pres pre data w h', keyUpdateOp_pres pre req w h',
    closeOp_pres pre w h', readOp_pres pre t ms total w h', (markFailed_inv pre a w h').2.1,
    T2_seal_none d ty c, by decide, by decide, fun hwr hf hsz hneed hku => ?_, fun hwr hneed => ?_, rfl⟩
  · unfold writeOp
    simp only [hsz, ite_false, run_getSt_bind, hwr, hf, hneed, decide_eq_true hku, Bool.not_false,
      Bool.and_self, ite_true]
  · unfold writeOp
    split
    · rfl
    · simp only [run_getSt_bind, hwr, hneed, Bool.and_false, Bool.false_and, Bool.false_eq_true,
        ite_false]

open Model in
/-- **T97 — KeyUpdate limits (RFC 9846 §4.7.3).** "Until receiving a subsequent KeyUpdate from
the peer, the sender MUST NOT send another KeyUpdate with request_update set to
"update_requested"." "sending implementations MUST NOT allow the epoch -- and hence the number of
key updates -- to exceed 2^48-1." "receiving implementations MUST NOT enforce this rule." "If a
sending implementation receives a KeyUpdate with request_update set to "update_requested", it MUST
NOT send its own KeyUpdate if that would cause it to exceed these limits and SHOULD instead ignore
the "update_requested" flag."

Proved: the application keys are epoch 3 and each KeyUpdate sent adds one, so `maxKeyUpdates`
KeyUpdates reach exactly epoch 2^48 − 1. `keyUpdateOp` (`Conn.keyUpdate`, the automatic update of
T96 and the answer to a peer's request) at the limit sends nothing and changes nothing (it
fails); below it, it sends one KeyUpdate, counts it, and sets update_requested only if asked to
and no request of ours is outstanding (`kuRequested`), which then becomes outstanding. Receiving a
KeyUpdate (`onKeyUpdate`, run by `handlePost` for every KeyUpdate) always moves the receiving
keys (no limit on the peer's epochs), clears our outstanding request, and answers a request only
below the limit; at the limit the request is ignored and nothing is sent. `kuSent` starts at 0
(`St` default) and only `keyUpdateOp` changes it, so it never exceeds `maxKeyUpdates`. -/
theorem T97_key_update_limits (req : Bool) (sec : ByteArray) (kl n : Nat) (w : World)
    (hf : w.st.failed = false) (hwr : w.st.wr = some (dirAt sec kl n)) (hn : n < keyRecordLimit) :
    3 + maxKeyUpdates = 2 ^ 48 - 1 ∧ ({} : St).kuSent = 0 ∧ ({} : St).kuRequested = false ∧
    (maxKeyUpdates ≤ w.st.kuSent →
      run (keyUpdateOp req) w = (.error "TLS: KeyUpdate limit reached (RFC 9846 §4.7.3)", w)) ∧
    (w.st.kuSent < maxKeyUpdates → run (keyUpdateOp req) w = (.ok (), { w with
      out := w.out ++ [sealedRun sec kl n [(22, hsMsg 24 (u8 (if req && !w.st.kuRequested then 1 else 0)))]]
      st := { w.st with wr := some (dirAt (nextTrafficSecret sec) kl 0), kuSent := w.st.kuSent + 1,
                        kuRequested := w.st.kuRequested || (req && !w.st.kuRequested) } })) ∧
    run (onKeyUpdate req) w = (.ok (), { w with
      out := w.out ++ (if req && decide (w.st.kuSent < maxKeyUpdates) then
        [sealedRun sec kl n [(22, hsMsg 24 (u8 0))]] else [])
      st := { w.st with
        rd := w.st.rd.next
        kuRequested := false
        wr := some (if req && decide (w.st.kuSent < maxKeyUpdates) then
          dirAt (nextTrafficSecret sec) kl 0 else dirAt sec kl n)
        kuSent := if req && decide (w.st.kuSent < maxKeyUpdates) then w.st.kuSent + 1
          else w.st.kuSent } }) := by
  refine ⟨by decide, rfl, rfl, fun hk => ?_, fun hk => keyUpdateOp_sends req sec kl n w hf hwr hn hk,
    onKeyUpdate_spec req sec kl n w hf hwr hn⟩
  simp only [keyUpdateOp, run_getSt_bind, hk, ite_true, run_abort]

open Model in
/-- **T98 — closure alerts (RFC 9846 §6.1).** close_notify: "This alert MUST be sent with
AlertLevel=warning." user_canceled: "This alert MUST be followed by a "close_notify"."
"Receiving implementations SHOULD continue to read data from the peer until a "close_notify" is
received." (and §1.2: "user_canceled" should be ignored).

Proved: the close_notify body is level warning (1), description 0, and so is user_canceled's
(level 1, "generally has AlertLevel=warning"); `alertRecord` (every alert either side sends)
sends user_canceled followed by close_notify: in plaintext before keys, and sealed under the
current key with consecutive sequence numbers after (T7b′); `markFailed (some 90)` sends both
records. A received user_canceled (an authenticated alert record with description 90, outside a
pending handshake message) is `userCanceled`, which a read treats like an empty data record: the
receiving direction moves on and the read continues (`readLoop` reads on after empty data). -/
theorem T98_closure_alerts (d d' : Dir) (r : ByteArray) (p : Option Dir) (sec : ByteArray)
    (kl n : Nat) (w : World) (hf : w.st.failed = false) (hwr : w.st.wr = some (dirAt sec kl n))
    (hn : n + 1 < keyRecordLimit) (hdr body c : ByteArray) (lvl : Nat) :
    alertBody 0 = u8 1 ++ u8 0 ∧ alertBody 90 = u8 1 ++ u8 90 ∧
    alertRecord none 90 = some (plainAlert 90 ++ plainAlert 0, none) ∧
    (alertRecord (some d) 90 = some (r, p) →
      r = sealRecord d.keys.key d.keys.iv d.seq 21 (alertBody 90) ++
        sealRecord d.keys.key d.keys.iv (d.seq + 1) 21 (alertBody 0)) ∧
    run (markFailed (some 90)) w = (.ok (), { w with
      out := w.out ++ [sealedRun sec kl n [(21, alertBody 90), (21, alertBody 0)]]
      st := { w.st with failed := true, wr := some (dirAt sec kl (n + 2)) } }) ∧
    (d.open hdr body = .ok ((c, 21), d') → parseAlert c = some (lvl, 90) →
      readStep d false (some (23, hdr, body)) = .userCanceled d') ∧
    readOutcome (.userCanceled d') = .deliver ByteArray.empty d' := by
  refine ⟨rfl, rfl, rfl, fun h => (T7_alert_sealed_user_canceled d r p h).2.1,
    markFailed_user_canceled sec kl n w hf hwr hn, fun ho hpa => ?_, rfl⟩
  simp [readStep, ho, hpa]

/-- **T99 — error alerts, general_error (RFC 9846 §6, §6.2).** "general_error: Sent to indicate an
error condition in cases when either it is not possible to determine the alert or the alert is
intended to be hidden." "All the alerts listed in Section 6.2 MUST be sent with AlertLevel=fatal
and MUST be treated as error alerts when received regardless of the AlertLevel in the message.
Unknown Alert types MUST be treated as error alerts."

Proved: `alertName` knows general_error (117); every alert LeanTLS sends other than the closure
alerts is level fatal (2); a received authenticated alert record whose description is neither
close_notify nor user_canceled (general_error and unknown descriptions included, whatever its
level) is `peerAlert`, on which a read fails without sending anything (T27, §6.2: "Upon ...
receipt of a fatal alert message, both parties MUST immediately close the connection"). -/
theorem T99_error_alerts (a lvl desc : Nat) (ha : a < 256) (h0 : a ≠ 0) (h90 : a ≠ 90) (d d' : Dir)
    (hdr body c : ByteArray) :
    alertName 117 = "general_error" ∧ rd8 (alertBody a) 0 = 2 ∧
    (d.open hdr body = .ok ((c, 21), d') → parseAlert c = some (lvl, desc) → desc ≠ 0 → desc ≠ 90 →
      readStep d false (some (23, hdr, body)) = .peerAlert lvl desc) ∧
    readOutcome (.peerAlert lvl desc) = .fail s!"TLS: peer alert: {alertName desc}" none := by
  refine ⟨rfl, ?_, fun ho hpa hd0 hd90 => ?_, rfl⟩
  · rw [(alertBody_fields a ha).2.1]; simp [h0, h90]
  · simp [readStep, ho, hpa, hd0, hd90]

/-- **T100 — corrected length bounds (RFC 9846 §1.2, §4.2.2, §4.4.1).** ClientHello:
`Extension extensions<7..2^16-1>;` ("Correct the lower bound on ClientHello.extensions").
CertificateRequest: `Extension extensions<0..2^16-1>;` ("Correct the lower bound on
CertificateRequest.extensions to be 0"). NewSessionTicket: LeanTLS never parses or sends one (T95).

Proved: the server's ClientHello parser (`parseClientHello`, whose extension block is
`parseCHExts`) fails on an extension block length below 7, which the server answers with
`decode_error` (T70); the client's CertificateRequest check accepts an empty extension block
syntactically and then answers `missing_extension` (no signature_algorithms), not
`decode_error`. -/
theorem T100_length_bounds (ch : ClientHello) (b : ByteArray) (i : Nat) (ctx : ByteArray) :
    (i + 2 ≤ b.size → rd16 b i < 7 →
      parseCHExts ch b i = .error "ClientHello extensions shorter than 7 bytes (RFC 9846 §4.2.2)") ∧
    (Parser.run parseCertificateRequest b = .ok (ctx, []) → checkCertificateRequest b = .error 109) ∧
    checkCertificateRequest (u8 0 ++ be16 0) = .error 109 := by
  refine ⟨fun h1 h2 => ?_, fun h => ?_, rfl⟩
  · simp [parseCHExts, bind, Parser.bind', Parser.n16, h1, h2, Parser.fail]
  · simp [checkCertificateRequest, h, crExtCheck]

/-- **T101 — the transcript hash (RFC 9846 §4.1).** "When the server responds to a ClientHello
with a HelloRetryRequest, the value of ClientHello1 is replaced with a special synthetic
handshake message of handshake type "message_hash" containing Hash(ClientHello1)."

Proved: `messageHash` (what both sides put into the transcript for the first ClientHello after a
HelloRetryRequest, T48) is the handshake message of type 254 holding the 32-byte SHA-256 hash of
ClientHello1. Both cipher suites LeanTLS implements use SHA-256, so the hash of the negotiated
suite is SHA-256 whichever is chosen; LeanTLS offers no PSK, so the PSK binder hash question of
§4.3.11 does not arise. -/
theorem T101_transcript_hash (ch1 : ByteArray) :
    messageHash ch1 = hsMsg 254 (SHA256.hash ch1) ∧ (SHA256.hash ch1).size = 32 ∧
    supportedSuites = [TLS_CHACHA20_POLY1305_SHA256, TLS_AES_128_GCM_SHA256] :=
  ⟨rfl, SHA256.hash_size ch1, rfl⟩

/-- **T102 — HelloRetryRequest and ServerHello checks new in RFC 9846 (§4.2.4, §4.2.3).** "If a
client receives a second HelloRetryRequest in the same connection (i.e., where the ClientHello was
itself in response to a HelloRetryRequest), it MUST abort the handshake with an
"unexpected_message" alert." "legacy_compression_method: A single byte which MUST have the value
0. If a TLS 1.3 ServerHello is received with any other value in this field, the client MUST abort
the handshake with an "illegal_parameter" alert."

Proved: `helloStep` (the client's decision on every ServerHello-type message) with a
HelloRetryRequest already received is `abort 10` (`unexpected_message`) for every
HelloRetryRequest (T14), which `clientAbort` sends (T33); and `checkHelloCommon` (run by
`helloStep` on every ServerHello and HelloRetryRequest) answers a TLS 1.3 ServerHello (legacy
version 0x0303, supported_versions 0x0304, our session id, an offered suite) with a non-zero
compression method with `illegal_parameter`. -/
theorem T102_hello_checks (sid : ByteArray) (g : Nat) (h0 sh : ServerHello) (allowed suites : List Nat)
    (hH : sh.isHRR = true) :
    helloStep sid g (some h0) sh suites = .abort 10 ∧
    (sh.legacyVersion = 0x0303 → 43 ∈ sh.extTypes → sh.version = 0x0304 → sh.sessionIdEcho = sid →
      sh.cipherSuite ∈ suites → sh.compression ≠ 0 → checkHelloCommon sid allowed sh suites = some 47) := by
  refine ⟨T14_second_hrr sid g h0 sh suites hH, fun h1 h2 h3 h4 h5 h6 => ?_⟩
  simp [checkHelloCommon, h1, h2, h3, h4, h5, h6]

/-- `Parser.run` (how every message and extension body is parsed) refuses data left over after
the structure (RFC 9846 §4.3: "receivers MUST abort the handshake with a "decode_error" alert if
there is data left over after parsing the structure"), and so does `Parser.sub` for a
length-delimited part. -/
theorem parser_leftover {α : Type} (p : Parser α) (b : ByteArray) (a : α) (j : Nat)
    (h : p b 0 = .ok (a, j)) (hj : j ≠ b.size) : ∃ e, Parser.run p b = .error e := by
  simp [Parser.run, h, hj]

/-- Every ClientHello extension the server reads (`chExt`: server_name, supported_groups,
signature_algorithms, ALPN, supported_versions, signature_algorithms_cert, key_share) is parsed
with `Parser.run`, so data left over after its structure is an error (`parser_leftover`), which
fails `applyCHExts` and hence `parseClientHello` (answered with `decode_error`, T70). -/
theorem chExt_parsed (acc : ClientHello) (t : Nat) (d : ByteArray)
    (ht : t ∈ ([0, 10, 13, 16, 43, 50, 51] : List Nat)) :
    ∃ (β : Type) (p : Parser β) (f : β → ClientHello), chExt acc t d = (Parser.run p d).map f := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, _, _, rfl⟩

theorem applyCHExts_error (acc : ClientHello) (t : Nat) (d : ByteArray) (es : List (Nat × ByteArray))
    (e : String) (h : chExt acc t d = .error e) : applyCHExts acc ((t, d) :: es) = .error e := by
  simp [applyCHExts, h]

/-- **T103 — named groups and the versions offered (RFC 9846 §4.3.7, §4.3.1).** "The
"named_group_list" MUST NOT contain any duplicate entries." "Implementations of this specification
MUST send this extension in the ClientHello containing all versions of TLS which they are prepared
to negotiate."

Proved: the client's supported_groups extension is exactly [X25519, P-256] (T22), two different
code points, and its supported_versions is exactly [0x0304] (T22): TLS 1.0, 1.1 and 1.2 are not
offered. -/
theorem T103_groups (r sid : ByteArray) (g : Nat) (pub : ByteArray) (host : String)
    (cookie : Option ByteArray) (suites : List Nat) :
    [GROUP_X25519, GROUP_SECP256R1].Nodup ∧
    clientHelloBody r sid (g, pub) host cookie suites =
      be16 0x0303 ++ r ++ vec8 sid ++ vec16 (concatAll (suites.map be16)) ++ vec8 (u8 0) ++
      vec16 (concatAll [
        serverNameExt host,
        ext 10 (vec16 (be16 GROUP_X25519 ++ be16 GROUP_SECP256R1)),
        ext 13 (vec16 (concatAll (sigAlgs.map be16))),
        ext 50 (vec16 (concatAll (sigAlgsCert.map be16))),
        ext 16 (vec16 (vec8 (ofString "http/1.1"))),
        ext 43 (vec8 (be16 0x0304)),
        ext 45 (vec8 (u8 1)),
        ext 51 (vec16 (be16 g ++ vec16 pub))] ++
        (match cookie with | some c => ext 44 c | none => ByteArray.empty)) :=
  ⟨by decide, (T22_client_hello r sid g pub host cookie suites).1⟩

/-! ## T104–T105: the server's private keys (not RFC 9846 sentences) -/

/-- **T104 — the RSA key loader's check is sound.** A PKCS#1 `RSAPrivateKey` (also inside
PKCS#8) is accepted (`Sign.rsaKeyOfDer`) only if `n = p·q` with `p ≠ q`, both at least 2,
`3 ≤ e < n`, `1 ≤ d < n`, `e·d ≡ 1 (mod lcm(p−1, q−1))` (λ(n) when `p`, `q` are prime), and the
CRT values agree: `dP = d mod (p−1)`, `dQ = d mod (q−1)`, `0 < qInv < p`, `q·qInv ≡ 1 (mod p)`.
Every CertificateVerify signature the server sends with any key passes LeanTLS's own verifier
for the key's public half before it is sent (`Sign.certVerify_verifies`), and a key is used only
if its public half is the certificate's key and a test signature verifies (`PrivKey.matches`,
T53). **What T83 still assumes:** that `p` and `q` are prime; only that gives "signing never
fails and verifies for every message". Checking primality at load time with a proof is not
feasible: a Pratt certificate needs the factorisation of `p − 1`, which the key file does not
carry, and an ECPP certificate for 1024-bit primes would have to be produced by an external tool
and checked by proved code far slower than loading; a probabilistic test proves nothing. A
composite `p` or `q` therefore cannot make the server send a wrong signature (it is checked
first), only make signing fail, which `matches` already catches at load time for the test
message. -/
theorem T104_rsa_key (s : List Nat) (k : Sign.PrivKey) (th salt sig : ByteArray) (sc : Nat) :
    (Sign.rsaKeyOfDer s = .ok k → ∃ v : Der.RsaPriv, k = .rsa v.n v.e v.d v.p v.q ∧
      2 ≤ v.p ∧ 2 ≤ v.q ∧ v.p ≠ v.q ∧ v.n = v.p * v.q ∧ 3 ≤ v.e ∧ v.e < v.n ∧ 1 ≤ v.d ∧ v.d < v.n ∧
      v.e * v.d % Nat.lcm (v.p - 1) (v.q - 1) = 1 ∧
      v.dP = v.d % (v.p - 1) ∧ v.dQ = v.d % (v.q - 1) ∧ 0 < v.qInv ∧ v.qInv < v.p ∧
      v.q * v.qInv % v.p = 1) ∧
    (Sign.certVerify k th salt = some (sc, sig) →
      X509.verifyCertificateVerify k.pubKey sc sig th = true) := by
  refine ⟨fun h => ?_, Sign.certVerify_verifies k th salt sc sig⟩
  obtain ⟨v, -, -, rfl, hcrt, hc⟩ := (Sign.rsaKeyOfDer_iff s _).mp h
  have hk := Sign.consistent_keyOk _ hc
  simp only [Sign.PrivKey.KeyOk] at hk
  simp only [Sign.crtOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcrt
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hcrt
  exact ⟨v, rfl, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2.1, hk.2.2.2.2.1, hk.2.2.2.2.2.1,
    hk.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.1, hk.2.2.2.2.2.2.2.2, h1, h2, h3, h4, h5⟩

/-- **T105 — the long-term ECDSA key on digits.** The server's P-256 private key is held as its
32 key octets (`PrivKey.ec sk q`), never as a `Nat`: the load check (`Sign.ecKeyOk`) converts
the octets to eight 32-bit digits (`Sign.keyDigits`, `CT.ofBE`), checks `1 ≤ d < n` with the
digit mask `candOk` (`Sign.keyInRange`), and computes the public point with the digit ladder
(`Sign.ecPubKey`, `CT.p256PubOfDigits`); signing (`Sign.ecdsaSignKey`) takes `d` as digits into
the Montgomery field (`Sign.sigMD`). Proved: a key that passes the check has 32 octets encoding
`d` with `1 ≤ d < n`, its digits are `d`'s, its public point is `ecPub d` (so `q` is `d·G`), and
`ecdsaSignKey` is the proved `ecdsaSignP256 d` (T82_digits); the signing core's event list does
not depend on the key's digits (nor on the nonce's or the digest's: `sigEvs`, T88–T92). The
`d mod n` of the old code is gone (the check refuses `d ≥ n`). What still runs on `Nat`: the
RFC 6979 nonce derivation's HMAC input `int2octets(d)` is the key octets themselves
(`rfc6979CTo`), and the DER and PEM decoding of the key file. -/
theorem T105_ec_key_digits (sk q digest : ByteArray) (h : Sign.ecKeyOk sk q = true) :
    sk.size = 32 ∧ 1 ≤ decodeBE sk ∧ decodeBE sk < EC.P256.n ∧
    Sign.keyDigits sk = CT.digitsOf 8 (decodeBE sk) ∧
    Sign.ecPubKey sk = some q ∧ Sign.ecPub (decodeBE sk) = some q ∧
    Sign.ecdsaSignKey sk digest = Sign.ecdsaSignP256 (decodeBE sk) digest ∧
    (∀ (kd xd : List UInt32) (e : Nat), kd.length = 8 → xd.length = 8 →
      (Sign.sigMD kd xd e (Sign.keyDigits sk) : Leak.Rec _).evs = Sign.sigEvs) := by
  have h' := h
  unfold Sign.ecKeyOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨hs, hr⟩, -⟩, hp⟩ := h
  obtain ⟨h1, h2⟩ := (Sign.keyInRange_iff sk hs).mp hr
  have hl := (Sign.keyDigits_spec sk hs).1
  refine ⟨hs, h1, h2, Sign.keyDigits_eq sk hs, hp, by rw [← Sign.ecPubKey_eq sk hs]; exact hp,
    Sign.ecdsaSignKey_eq sk hs h2 digest, fun kd xd e hk hx => Sign.sigMD_evs kd xd _ e hk hx hl⟩

end LeanTLS.Requirements
