import LeanTLS
import LeanTLS.Spec.Defs.Model
import LeanTLS.Spec.Defs.X509
import LeanTLS.Spec.Defs.Curve
import LeanTLS.Spec.Defs.Prims
import LeanTLS.Spec.SHA2Spec
import LeanTLS.Spec.ChaChaSpec
import LeanTLS.Spec.HmacSpec
import LeanTLS.Spec.X25519Spec
import LeanTLS.Spec.PemSpec
import LeanTLS.Spec.RSASpec
import LeanTLS.Curve.Spec
/-!
# Secondary specs: RFC 9846 requirements T93-T105 (`LeanTLS/Requirements/Rfc9846.lean`)

Each statement is the statement of the requirement theorem it names, copied word for word;
the theorem proves it. The primary specs in `SPECS_FOR_HUMANS` are conjunctions of these.
Kept identical to the requirement theorems: each proof in
`LeanTLSProofs/Secondary` is the theorem itself (`@T…`), so any drift fails the build.
-/

namespace LeanTLS.Requirements.Spec
open LeanTLS TLS13 Record

open Model in
/--SECONDARY SPEC
T93 — key shares are never reused (RFC 9846 §4.3.8).
Proved by `LeanTLS.Requirements.T93_key_shares`.
-/
def T93_key_shares : Prop :=
  ∀ (host : String) (roots : List X509.Cert) (ins : Bool) (ms total : Nat)
    (su : List Nat) (w : World) (s : St) (pick : Option String → List Server.Identity)
    (ident : Server.Identity) (ch : ClientHello) (pre : ByteArray) (ccs : Bool) (group : Nat)
    (peer : ByteArray) (alpn : Bool) (suite : Nat),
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
    run (Server.serverAccept pick ms) { w with st := s } = run (Server.serverAccept pick ms) w

/--SECONDARY SPEC
T94 — only TLS 1.3 is negotiated; legacy_version must be 0x0303 (RFC 9846 §4.2.2, §4.2.3, Appendix E.5).
Proved by `LeanTLS.Requirements.T94_versions`.
-/
def T94_versions : Prop :=
  ∀ (sid : ByteArray) (allowed suites : List Nat) (sh : ServerHello)
    (ch : ClientHello) (scheme : Nat),
    (checkHelloCommon sid allowed sh suites = none →
      sh.legacyVersion = 0x0303 ∧ 43 ∈ sh.extTypes ∧ sh.version = 0x0304) ∧
    (43 ∈ sh.extTypes → sh.legacyVersion ≠ 0x0303 → checkHelloCommon sid allowed sh suites = some 70) ∧
    (ch.legacyVersion ≠ 0x0303 → serverChoice ch scheme = .alert 70) ∧
    (∀ g k sc alpn, serverChoice ch scheme = .accept g k sc alpn →
      ch.legacyVersion = 0x0303 ∧ 0x0304 ∈ ch.versions)

open Model in
/--SECONDARY SPEC
T95 — NewSessionTicket is ignored (RFC 9846 §4.7.1).
Proved by `LeanTLS.Requirements.T95_new_session_ticket`.
-/
def T95_new_session_ticket : Prop :=
  ∀ (body rest : ByteArray) (k : Nat) (w : World)
    (hp : parseHs w.st.hsbuf = some (4, body, rest)),
    postHandshake true 4 body rest = .ignore ∧
    run (handlePost true (k + 1)) w = run (handlePost true k) { w with st := { w.st with hsbuf := rest } }

open Model in
/--SECONDARY SPEC
T96 — key usage limits (RFC 9846 §5.5).
Proved by `LeanTLS.Requirements.T96_key_usage`.
-/
def T96_key_usage : Prop :=
  ∀ (pre : ByteArray) (w : World) (h : SealInv pre w) (data : ByteArray)
    (req t : Bool) (ms : Nat) (total : Option Nat) (a : Option Nat) (d : Dir) (ty : UInt8) (c : ByteArray),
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
    needsKeyUpdate d data.size = decide (keyRecordLimit < d.seq + (data.size / 16384 + 1) + 1)

open Model in
/--SECONDARY SPEC
T97 — KeyUpdate limits (RFC 9846 §4.7.3).
Proved by `LeanTLS.Requirements.T97_key_update_limits`.
-/
def T97_key_update_limits : Prop :=
  ∀ (req : Bool) (sec : ByteArray) (kl n : Nat) (w : World)
    (hf : w.st.failed = false) (hwr : w.st.wr = some (dirAt sec kl n)) (hn : n < keyRecordLimit),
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
          else w.st.kuSent } })

open Model in
/--SECONDARY SPEC
T98 — closure alerts (RFC 9846 §6.1).
Proved by `LeanTLS.Requirements.T98_closure_alerts`.
-/
def T98_closure_alerts : Prop :=
  ∀ (d d' : Dir) (r : ByteArray) (p : Option Dir) (sec : ByteArray)
    (kl n : Nat) (w : World) (hf : w.st.failed = false) (hwr : w.st.wr = some (dirAt sec kl n))
    (hn : n + 1 < keyRecordLimit) (hdr body c : ByteArray) (lvl : Nat),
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
    readOutcome (.userCanceled d') = .deliver ByteArray.empty d'

/--SECONDARY SPEC
T99 — error alerts, general_error (RFC 9846 §6, §6.2).
Proved by `LeanTLS.Requirements.T99_error_alerts`.
-/
def T99_error_alerts : Prop :=
  ∀ (a lvl desc : Nat) (ha : a < 256) (h0 : a ≠ 0) (h90 : a ≠ 90) (d d' : Dir)
    (hdr body c : ByteArray),
    alertName 117 = "general_error" ∧ rd8 (alertBody a) 0 = 2 ∧
    (d.open hdr body = .ok ((c, 21), d') → parseAlert c = some (lvl, desc) → desc ≠ 0 → desc ≠ 90 →
      readStep d false (some (23, hdr, body)) = .peerAlert lvl desc) ∧
    readOutcome (.peerAlert lvl desc) = .fail s!"TLS: peer alert: {alertName desc}" none

/--SECONDARY SPEC
T100 — corrected length bounds (RFC 9846 §1.2, §4.2.2, §4.4.1).
Proved by `LeanTLS.Requirements.T100_length_bounds`.
-/
def T100_length_bounds : Prop :=
  ∀ (ch : ClientHello) (b : ByteArray) (i : Nat) (ctx : ByteArray),
    (i + 2 ≤ b.size → rd16 b i < 7 →
      parseCHExts ch b i = .error "ClientHello extensions shorter than 7 bytes (RFC 9846 §4.2.2)") ∧
    (Parser.run parseCertificateRequest b = .ok (ctx, []) → checkCertificateRequest b = .error 109) ∧
    checkCertificateRequest (u8 0 ++ be16 0) = .error 109

/--SECONDARY SPEC
T101 — the transcript hash (RFC 9846 §4.1).
Proved by `LeanTLS.Requirements.T101_transcript_hash`.
-/
def T101_transcript_hash : Prop :=
  ∀ (ch1 : ByteArray),
    messageHash ch1 = hsMsg 254 (SHA256.hash ch1) ∧ (SHA256.hash ch1).size = 32 ∧
    supportedSuites = [TLS_CHACHA20_POLY1305_SHA256, TLS_AES_128_GCM_SHA256]

/--SECONDARY SPEC
T102 — HelloRetryRequest and ServerHello checks new in RFC 9846 (§4.2.4, §4.2.3).
Proved by `LeanTLS.Requirements.T102_hello_checks`.
-/
def T102_hello_checks : Prop :=
  ∀ (sid : ByteArray) (g : Nat) (h0 sh : ServerHello) (allowed suites : List Nat)
    (hH : sh.isHRR = true),
    helloStep sid g (some h0) sh suites = .abort 10 ∧
    (sh.legacyVersion = 0x0303 → 43 ∈ sh.extTypes → sh.version = 0x0304 → sh.sessionIdEcho = sid →
      sh.cipherSuite ∈ suites → sh.compression ≠ 0 → checkHelloCommon sid allowed sh suites = some 47)

/--SECONDARY SPEC
T103 — named groups and the versions offered (RFC 9846 §4.3.7, §4.3.1).
Proved by `LeanTLS.Requirements.T103_groups`.
-/
def T103_groups : Prop :=
  ∀ (r sid : ByteArray) (g : Nat) (pub : ByteArray) (host : String)
    (cookie : Option ByteArray) (suites : List Nat),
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
        (match cookie with | some c => ext 44 c | none => ByteArray.empty))

/--SECONDARY SPEC
T104 — the RSA key loader's check is sound.
Proved by `LeanTLS.Requirements.T104_rsa_key`.
-/
def T104_rsa_key : Prop :=
  ∀ (s : List Nat) (k : Sign.PrivKey) (th salt sig : ByteArray) (sc : Nat),
    (Sign.rsaKeyOfDer s = .ok k → ∃ v : Der.RsaPriv, k = .rsa v.n v.e v.d v.p v.q ∧
      2 ≤ v.p ∧ 2 ≤ v.q ∧ v.p ≠ v.q ∧ v.n = v.p * v.q ∧ 3 ≤ v.e ∧ v.e < v.n ∧ 1 ≤ v.d ∧ v.d < v.n ∧
      v.e * v.d % Nat.lcm (v.p - 1) (v.q - 1) = 1 ∧
      v.dP = v.d % (v.p - 1) ∧ v.dQ = v.d % (v.q - 1) ∧ 0 < v.qInv ∧ v.qInv < v.p ∧
      v.q * v.qInv % v.p = 1) ∧
    (Sign.certVerify k th salt = some (sc, sig) →
      X509.verifyCertificateVerify k.pubKey sc sig th = true)

/--SECONDARY SPEC
T105 — the long-term ECDSA key on digits.
Proved by `LeanTLS.Requirements.T105_ec_key_digits`.
-/
def T105_ec_key_digits : Prop :=
  ∀ (sk q digest : ByteArray) (h : Sign.ecKeyOk sk q = true),
    sk.size = 32 ∧ 1 ≤ decodeBE sk ∧ decodeBE sk < EC.P256.n ∧
    Sign.keyDigits sk = CT.digitsOf 8 (decodeBE sk) ∧
    Sign.ecPubKey sk = some q ∧ Sign.ecPub (decodeBE sk) = some q ∧
    Sign.ecdsaSignKey sk digest = Sign.ecdsaSignP256 (decodeBE sk) digest ∧
    (∀ (kd xd : List UInt32) (e : Nat), kd.length = 8 → xd.length = 8 →
      (Sign.sigMD kd xd e (Sign.keyDigits sk) : Leak.Rec _).evs = Sign.sigEvs)

end LeanTLS.Requirements.Spec
