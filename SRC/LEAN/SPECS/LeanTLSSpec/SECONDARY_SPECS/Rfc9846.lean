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
# Secondary specs: RFC 9846 requirements T1-T41, T49-T54, T59-T68 (`LeanTLS/Requirements.lean`)

Each statement is the statement of the requirement theorem it names, copied word for word;
the theorem proves it. The primary specs in `SPECS_FOR_HUMANS` are conjunctions of these.
Kept identical to the requirement theorems: each proof in
`LeanTLSProofs/Secondary` is the theorem itself (`@T…`), so any drift fails the build.
-/

namespace LeanTLS.Requirements.Spec
open LeanTLS TLS13 Record

/--SECONDARY SPEC
T1 — per-record nonce (§5.3).
Proved by `LeanTLS.Requirements.T1_nonce`.
-/
def T1_nonce : Prop :=
  ∀ (iv : ByteArray) (s t : Nat) (hs : s < 2 ^ 64) (ht : t < 2 ^ 64),
    nonce iv s = xorWith iv (zeros 4 ++ beN 8 s) ∧
    (iv.size = 12 → nonce iv s = nonce iv t → s = t)

/--SECONDARY SPEC
T2a — sequence numbers start at zero (§5.3).
Proved by `LeanTLS.Requirements.T2_ofSecret`.
-/
def T2_ofSecret : Prop :=
  ∀ (sec : ByteArray) (keyLen : Nat),
    (Dir.ofSecret sec keyLen).seq = 0 ∧ (Dir.ofSecret sec keyLen).keys.iv.size = 12

/--SECONDARY SPEC
T2b — one sequence number per record, no wrap (§5.3).
Proved by `LeanTLS.Requirements.T2_seal`.
-/
def T2_seal : Prop :=
  ∀ (d : Dir) (ty : UInt8) (c r : ByteArray) (d' : Dir)
    (h : d.seal ty c = some (r, d')),
    d.seq < keyRecordLimit ∧ r = sealRecord d.keys.key d.keys.iv d.seq ty c ∧
    d'.seq = d.seq + 1 ∧ d'.keys = d.keys ∧ d'.secret = d.secret

/--SECONDARY SPEC
T2_seal_none
Proved by `LeanTLS.Requirements.T2_seal_none`.
-/
def T2_seal_none : Prop :=
  ∀ (d : Dir) (ty : UInt8) (c : ByteArray),
    d.seal ty c = none ↔ keyRecordLimit ≤ d.seq

/--SECONDARY SPEC
T2c — receiving side (§5.3).
Proved by `LeanTLS.Requirements.T2_open`.
-/
def T2_open : Prop :=
  ∀ (d : Dir) (hdr body : ByteArray) (r : ByteArray × UInt8) (d' : Dir)
    (h : d.open hdr body = .ok (r, d')),
    d.seq < 2 ^ 64 ∧ openChecked d.keys.key d.keys.iv d.seq hdr body = .ok r ∧
    d'.seq = d.seq + 1 ∧ d'.keys = d.keys ∧ d'.secret = d.secret

/--SECONDARY SPEC
T2e — consecutive records written on a connection use strictly increasing sequence numbers (§5.3).
Proved by `LeanTLS.Requirements.T2_writes`.
-/
def T2_writes : Prop :=
  ∀ (d : Dir) (ws : List (UInt8 × ByteArray)) (outs : List ByteArray) (d' : Dir)
    (h : writeRun d ws = some (outs, d')),
    ∃ (rss : List (List ByteArray)) (ms : List (UInt8 × ByteArray)),
      outs = rss.map concatAll ∧ rss.flatten.length = ms.length ∧ d'.seq = d.seq + ms.length ∧
      ∀ i (hi : i < ms.length), d.seq + i < keyRecordLimit ∧ ms[i].2.size ≤ 2 ^ 14 ∧
        rss.flatten[i]? = some (sealRecord d.keys.key d.keys.iv (d.seq + i) ms[i].1 ms[i].2)

/--SECONDARY SPEC
T2d — no nonce reuse within a direction (§5.3, combining T1 and T2).
Proved by `LeanTLS.Requirements.T2_no_nonce_reuse`.
-/
def T2_no_nonce_reuse : Prop :=
  ∀ (sec : ByteArray) (keyLen : Nat) (ms : List (UInt8 × ByteArray))
    (rs : List ByteArray) (d' : Dir) (h : sealRun (Dir.ofSecret sec keyLen) ms = some (rs, d'))
    (i j : Nat) (hi : i < ms.length) (hj : j < ms.length) (hij : i ≠ j),
    rs[i]? = some (sealRecord (Dir.ofSecret sec keyLen).keys.key (Dir.ofSecret sec keyLen).keys.iv
      i ms[i].1 ms[i].2) ∧
    nonce (Dir.ofSecret sec keyLen).keys.iv i ≠ nonce (Dir.ofSecret sec keyLen).keys.iv j

/--SECONDARY SPEC
T3 — record length limits (§5.1, §5.2).
Proved by `LeanTLS.Requirements.T3_record_length`.
-/
def T3_record_length : Prop :=
  ∀ (ty len : Nat),
    (checkRecordLen ty len = none ↔ len ≤ maxRecordLen ty) ∧
    (checkRecordLen ty len = none ∨ checkRecordLen ty len = some 22) ∧
    maxRecordLen 23 = 2 ^ 14 + 256 ∧ (ty ≠ 23 → maxRecordLen ty = 2 ^ 14)

/--SECONDARY SPEC
T4 — AEAD failure (§5.2).
Proved by `LeanTLS.Requirements.T4_bad_record_mac`.
-/
def T4_bad_record_mac : Prop :=
  ∀ (key iv : ByteArray) (seq : Nat) (hdr body : ByteArray)
    (h : AEAD.openMsg key (nonce iv seq) hdr body = none),
    openChecked key iv seq hdr body = .error 20

/--SECONDARY SPEC
T4_released_only_if_authentic
Proved by `LeanTLS.Requirements.T4_released_only_if_authentic`.
-/
def T4_released_only_if_authentic : Prop :=
  ∀ (key iv : ByteArray) (seq : Nat) (hdr body c : ByteArray)
    (ty : UInt8) (h : openChecked key iv seq hdr body = .ok (c, ty)),
    16 ≤ body.size ∧
    body.extract (body.size - 16) body.size =
      AEAD.tag key (nonce iv seq) hdr (body.extract 0 (body.size - 16)) ∧
    parseInner (AEAD.crypt key (nonce iv seq) (body.extract 0 (body.size - 16))) =
      some (c, ty)

/--SECONDARY SPEC
T5 — inner plaintext (§5.2, §5.4).
Proved by `LeanTLS.Requirements.T5_inner_plaintext`.
-/
def T5_inner_plaintext : Prop :=
  ∀ (key iv : ByteArray) (seq : Nat) (hdr body c : ByteArray) (ty : UInt8)
    (h : openChecked key iv seq hdr body = .ok (c, ty)),
    ∃ pt, AEAD.openMsg key (nonce iv seq) hdr body = some pt ∧ pt.size ≤ 2 ^ 14 + 1 ∧
      c.size ≤ 2 ^ 14 ∧
      ∃ i, i < pt.size ∧ c = pt.extract 0 i ∧ ty = byteAt pt i ∧ ty ≠ 0 ∧
        ∀ j, i < j → j < pt.size → byteAt pt j = 0

/--SECONDARY SPEC
T5_all_zero
Proved by `LeanTLS.Requirements.T5_all_zero`.
-/
def T5_all_zero : Prop :=
  ∀ (key iv : ByteArray) (seq : Nat) (hdr body pt : ByteArray)
    (h : AEAD.openMsg key (nonce iv seq) hdr body = some pt) (hs : pt.size ≤ 2 ^ 14 + 1)
    (hz : ∀ j, j < pt.size → byteAt pt j = 0),
    openChecked key iv seq hdr body = .error 10

/--SECONDARY SPEC
T5_too_long
Proved by `LeanTLS.Requirements.T5_too_long`.
-/
def T5_too_long : Prop :=
  ∀ (key iv : ByteArray) (seq : Nat) (hdr body pt : ByteArray)
    (h : AEAD.openMsg key (nonce iv seq) hdr body = some pt) (hs : pt.size > 2 ^ 14 + 1),
    openChecked key iv seq hdr body = .error 22

/--SECONDARY SPEC
T6 — no empty handshake or alert fragments (§5.1, §5.4).
Proved by `LeanTLS.Requirements.T6_no_empty_fragments`.
-/
def T6_no_empty_fragments : Prop :=
  ∀ (key iv : ByteArray) (seq : Nat) (hdr body c : ByteArray)
    (ty : UInt8) (h : openChecked key iv seq hdr body = .ok (c, ty)) (hty : ty = 21 ∨ ty = 22),
    c.size ≠ 0

/--SECONDARY SPEC
T6_plain_fragment
Proved by `LeanTLS.Requirements.T6_plain_fragment`.
-/
def T6_plain_fragment : Prop :=
  ∀ (ty : Nat) (b : ByteArray) (hty : ty = 21 ∨ ty = 22) (hb : b.size = 0),
    checkPlainFragment ty b = some 10

/--SECONDARY SPEC
T7 — what a protected record looks like on the wire (§5.1, §5.2, §5.4).
Proved by `LeanTLS.Requirements.T7_record_format`.
-/
def T7_record_format : Prop :=
  ∀ (key iv : ByteArray) (seq : Nat) (ty : UInt8) (c : ByteArray)
    (hc : c.size ≤ 2 ^ 14),
    sealRecord key iv seq ty c =
      (u8 23 ++ be16 0x0303 ++ be16 (c.size + 17)) ++
        AEAD.sealMsg key (nonce iv seq) (u8 23 ++ be16 0x0303 ++ be16 (c.size + 17))
          (c ++ Record.single ty ++ zeros 0) ∧
    (∀ k n a m, (AEAD.sealMsg k n a m).size = m.size + 16) ∧
    c.size + 17 ≤ 2 ^ 14 + 256

/--SECONDARY SPEC
T7b — the alert records sent after the keys change are protected.
Proved by `LeanTLS.Requirements.T7_alert_sealed`.
-/
def T7_alert_sealed : Prop :=
  ∀ (d : Dir) (a : Nat) (r : ByteArray) (p : Option Dir) (ha : a ≠ 90)
    (h : alertRecord (some d) a = some (r, p)),
    d.seq < keyRecordLimit ∧ r = sealRecord d.keys.key d.keys.iv d.seq 21 (alertBody a) ∧
      ∃ d', p = some d' ∧ d'.seq = d.seq + 1 ∧ d'.keys = d.keys

/--SECONDARY SPEC
T7b′ — a sent user_canceled is followed by close_notify
Proved by `LeanTLS.Requirements.T7_alert_sealed_user_canceled`.
-/
def T7_alert_sealed_user_canceled : Prop :=
  ∀ (d : Dir) (r : ByteArray) (p : Option Dir)
    (h : alertRecord (some d) 90 = some (r, p)),
    d.seq + 1 < keyRecordLimit ∧
    r = sealRecord d.keys.key d.keys.iv d.seq 21 (alertBody 90) ++
      sealRecord d.keys.key d.keys.iv (d.seq + 1) 21 (alertBody 0) ∧
      ∃ d', p = some d' ∧ d'.seq = d.seq + 2 ∧ d'.keys = d.keys

/--SECONDARY SPEC
T7c — the length of what is sent (§5.1, §5.2).
Proved by `LeanTLS.Requirements.T7_sent_length`.
-/
def T7_sent_length : Prop :=
  ∀ (d : Dir) (ty : UInt8) (data out : ByteArray) (d' : Dir)
    (h : d.sealAll ty data = some (out, d')),
    ∃ (cs rs : List ByteArray), sealRun d (cs.map (ty, ·)) = some (rs, d') ∧ out = concatAll rs ∧
      ∀ c ∈ cs, c.size ≤ 2 ^ 14 ∧ c.size + 17 ≤ 2 ^ 14 + 256

/--SECONDARY SPEC
T8 — change_cipher_spec and unexpected records (§5).
Proved by `LeanTLS.Requirements.T8_ccs`.
-/
def T8_ccs : Prop :=
  ∀ (b : ByteArray),
    isCompatCCS b = true ↔ b.size = 1 ∧ byteAt b 0 = 1

/--SECONDARY SPEC
T8_hs_ccs
Proved by `LeanTLS.Requirements.T8_hs_ccs`.
-/
def T8_hs_ccs : Prop :=
  ∀ (pending : Bool) (b : ByteArray),
    (checkHsCCS pending b = none ↔ pending = false ∧ b.size = 1 ∧ byteAt b 0 = 1) ∧
    (checkHsCCS pending b = none ∨ checkHsCCS pending b = some 10)

/--SECONDARY SPEC
T8_unexpected_record
Proved by `LeanTLS.Requirements.T8_unexpected_record`.
-/
def T8_unexpected_record : Prop :=
  ∀ (d : Dir) (p : Bool) (ty : Nat) (hdr body : ByteArray)
    (hty : ty ≠ 23),
    readStep d p (some (ty, hdr, body)) = .fatal 10

/--SECONDARY SPEC
T8_unexpected_inner
Proved by `LeanTLS.Requirements.T8_unexpected_inner`.
-/
def T8_unexpected_inner : Prop :=
  ∀ (d : Dir) (p : Bool) (hdr body c : ByteArray) (ity : UInt8) (d' : Dir)
    (h : d.open hdr body = .ok ((c, ity), d')) (h1 : ity ≠ 23) (h2 : ity ≠ 22) (h3 : ity ≠ 21),
    readStep d p (some (23, hdr, body)) = .fatal 10

/--SECONDARY SPEC
T9 — after the handshake: what is released, alerts, closure (§5.1, §5.2, §6, §6.1).
Proved by `LeanTLS.Requirements.T9_data`.
-/
def T9_data : Prop :=
  ∀ (d : Dir) (p : Bool) (ty : Nat) (hdr body c : ByteArray) (d' : Dir)
    (h : readStep d p (some (ty, hdr, body)) = .data c d'),
    ty = 23 ∧ p = false ∧ d.seq < 2 ^ 64 ∧
    openChecked d.keys.key d.keys.iv d.seq hdr body = .ok (c, 23) ∧
    d'.seq = d.seq + 1 ∧ d'.keys = d.keys

/--SECONDARY SPEC
T9_bad_record_mac
Proved by `LeanTLS.Requirements.T9_bad_record_mac`.
-/
def T9_bad_record_mac : Prop :=
  ∀ (d : Dir) (p : Bool) (hdr body : ByteArray) (hlt : d.seq < 2 ^ 64)
    (h : AEAD.openMsg d.keys.key (nonce d.keys.iv d.seq) hdr body = none),
    readStep d p (some (23, hdr, body)) = .fatal 20

/--SECONDARY SPEC
T9_close_notify
Proved by `LeanTLS.Requirements.T9_close_notify`.
-/
def T9_close_notify : Prop :=
  ∀ (d : Dir) (p : Bool) (ty : Nat) (hdr body : ByteArray)
    (h : readStep d p (some (ty, hdr, body)) = .closeNotify),
    ty = 23 ∧ ∃ c d', openChecked d.keys.key d.keys.iv d.seq hdr body = .ok (c, 21) ∧
      d.open hdr body = .ok ((c, 21), d') ∧ c.size = 2 ∧ rd8 c 1 = 0

/--SECONDARY SPEC
T9_eof
Proved by `LeanTLS.Requirements.T9_eof`.
-/
def T9_eof : Prop :=
  ∀ (d : Dir) (p : Bool),
    readStep d p none = .truncated

/--SECONDARY SPEC
T9 read contract.
Proved by `LeanTLS.Requirements.T9_read_contract`.
-/
def T9_read_contract : Prop :=
  ∀ (d : Dir) (p : Bool) (r : Option (Nat × ByteArray × ByteArray)),
    (readStep d p r = .closeNotify → ∃ hdr body c d', r = some (23, hdr, body) ∧
      d.open hdr body = .ok ((c, 21), d') ∧ c.size = 2 ∧ rd8 c 1 = 0) ∧
    (r = none → readStep d p r = .truncated)

/--SECONDARY SPEC
T9 interleaving (§5.1).
Proved by `LeanTLS.Requirements.T9_no_interleave`.
-/
def T9_no_interleave : Prop :=
  ∀ (d : Dir) (hdr body c : ByteArray) (ity : UInt8) (d' : Dir)
    (h : d.open hdr body = .ok ((c, ity), d')) (h22 : ity ≠ 22),
    readStep d true (some (23, hdr, body)) = .fatal 10

/--SECONDARY SPEC
T9 read outcome.
Proved by `LeanTLS.Requirements.T9_read_outcome`.
-/
def T9_read_outcome : Prop :=
  ∀ (d : Dir) (p : Bool) (r : Option (Nat × ByteArray × ByteArray)),
    (readOutcome (readStep d p r) = .endOfData → ∃ hdr body c d', r = some (23, hdr, body) ∧
      d.open hdr body = .ok ((c, 21), d') ∧ c.size = 2 ∧ rd8 c 1 = 0) ∧
    (r = none → readOutcome (readStep d p r) = .fail truncationError none)

/--SECONDARY SPEC
T10 — HKDF-Expand-Label encodes `HkdfLabel` exactly (§7.1).
Proved by `LeanTLS.Requirements.T10_hkdfLabel`.
-/
def T10_hkdfLabel : Prop :=
  ∀ (len : Nat) (label : String) (ctx : ByteArray) (hlen : len < 65536)
    (hl : (ofString ("tls13 " ++ label)).size < 256) (hc : ctx.size < 256),
    let L := ofString ("tls13 " ++ label)
    let b := hkdfLabel len label ctx
    (∀ secret, expandLabel secret label ctx len = HKDF.expand secret b len) ∧
    rd16 b 0 = len ∧ rd8 b 2 = L.size ∧ b.extract 3 (3 + L.size) = L ∧
    rd8 b (3 + L.size) = ctx.size ∧ b.extract (4 + L.size) b.size = ctx

/--SECONDARY SPEC
T11 — the key schedule computes the RFC formulas (§7.1, §7.2, §7.3, §4.5.4).
Proved by `LeanTLS.Requirements.T11_key_schedule`.
-/
def T11_key_schedule : Prop :=
  ∀ (shared chsh master t secret baseKey : ByteArray) (label : String)
    (msgs : ByteArray),
    deriveSecret secret label msgs = expandLabel secret label (SHA256.hash msgs) 32 ∧
    HKDF.extract secret shared = hmac secret shared ∧
    (handshakeSecrets shared chsh).handshake =
      HKDF.extract (deriveSecret (HKDF.extract (zeros 32) (zeros 32)) "derived" ByteArray.empty)
        shared ∧
    (handshakeSecrets shared chsh).clientHs =
      deriveSecret (handshakeSecrets shared chsh).handshake "c hs traffic" chsh ∧
    (handshakeSecrets shared chsh).serverHs =
      deriveSecret (handshakeSecrets shared chsh).handshake "s hs traffic" chsh ∧
    (handshakeSecrets shared chsh).master =
      HKDF.extract (deriveSecret (handshakeSecrets shared chsh).handshake "derived" ByteArray.empty)
        (zeros 32) ∧
    appSecrets master t =
      (deriveSecret master "c ap traffic" t, deriveSecret master "s ap traffic" t) ∧
    nextTrafficSecret secret = expandLabel secret "traffic upd" ByteArray.empty 32 ∧
    trafficKeys secret = { key := expandLabel secret "key" ByteArray.empty 32,
                           iv := expandLabel secret "iv" ByteArray.empty 12 } ∧
    finishedVerify baseKey t =
      hmac (expandLabel baseKey "finished" ByteArray.empty 32) (SHA256.hash t) ∧
    messageHash msgs = hsMsg 254 (SHA256.hash msgs)

/--SECONDARY SPEC
T12 — the client accepts a ServerHello only if (§4.2.3, §4.2.4, §4.3, §4.3.1, §4.3.8, Appendix E.5):
Proved by `LeanTLS.Requirements.T12_serverHello_accepted`.
-/
def T12_serverHello_accepted : Prop :=
  ∀ (sid : ByteArray) (g : Nat) (hrr : Option ServerHello)
    (sh : ServerHello) (suites : List Nat) (h : helloStep sid g hrr sh suites = .proceed),
    sh.isHRR = false ∧ sh.legacyVersion = 0x0303 ∧ 43 ∈ sh.extTypes ∧ sh.version = 0x0304 ∧
    sh.sessionIdEcho = sid ∧ sh.cipherSuite ∈ suites ∧ sh.compression = 0 ∧
    sh.extTypes.Nodup ∧ (∀ e ∈ sh.extTypes, e = 43 ∨ e = 51) ∧ 51 ∈ sh.extTypes ∧
    sh.keyShareGroup = g ∧ (∀ h0, hrr = some h0 → sh.cipherSuite = h0.cipherSuite)

/--SECONDARY SPEC
T13 — downgrade protection (§4.2.3).
Proved by `LeanTLS.Requirements.T13_downgrade`.
-/
def T13_downgrade : Prop :=
  ∀ (sid : ByteArray) (g : Nat) (hrr : Option ServerHello) (sh : ServerHello)
    (suites : List Nat)
    (hH : sh.isHRR = false) (hlv : 0x0300 < sh.legacyVersion) (h43 : 43 ∉ sh.extTypes)
    (hs : sh.random.extract 24 32 = downgradeTLS12 ∨ sh.random.extract 24 32 = downgradeTLS11),
    helloStep sid g hrr sh suites = .abort 47

/--SECONDARY SPEC
T13_tls12
Proved by `LeanTLS.Requirements.T13_tls12`.
-/
def T13_tls12 : Prop :=
  ∀ (sid : ByteArray) (g : Nat) (hrr : Option ServerHello) (sh : ServerHello)
    (suites : List Nat)
    (hH : sh.isHRR = false) (hlv : 0x0300 < sh.legacyVersion) (h43 : 43 ∉ sh.extTypes)
    (hs : ¬ (sh.random.extract 24 32 = downgradeTLS12 ∨ sh.random.extract 24 32 = downgradeTLS11)),
    helloStep sid g hrr sh suites = .abort 70

/--SECONDARY SPEC
T13_ssl3
Proved by `LeanTLS.Requirements.T13_ssl3`.
-/
def T13_ssl3 : Prop :=
  ∀ (sid : ByteArray) (g : Nat) (hrr : Option ServerHello) (sh : ServerHello)
    (suites : List Nat) (hH : sh.isHRR = false) (hlv : sh.legacyVersion ≤ 0x0300),
    helloStep sid g hrr sh suites = .abort 70

/--SECONDARY SPEC
T14 — HelloRetryRequest (§4.2.4, §4.3.8, §4.3.2).
Proved by `LeanTLS.Requirements.T14_second_hrr`.
-/
def T14_second_hrr : Prop :=
  ∀ (sid : ByteArray) (g : Nat) (h0 sh : ServerHello) (suites : List Nat)
    (hH : sh.isHRR = true),
    helloStep sid g (some h0) sh suites = .abort 10

/--SECONDARY SPEC
T14_retry
Proved by `LeanTLS.Requirements.T14_retry`.
-/
def T14_retry : Prop :=
  ∀ (sid : ByteArray) (g g' : Nat) (sh : ServerHello) (cookie : Option ByteArray)
    (suites : List Nat) (h : helloStep sid g none sh suites = .retry g' cookie),
    sh.isHRR = true ∧ sh.legacyVersion = 0x0303 ∧ sh.version = 0x0304 ∧ sh.sessionIdEcho = sid ∧
    sh.cipherSuite ∈ suites ∧ sh.compression = 0 ∧ sh.extTypes.Nodup ∧
    (∀ e ∈ sh.extTypes, e = 43 ∨ e = 51 ∨ e = 44) ∧ cookie = sh.cookie ∧
    ((51 ∈ sh.extTypes ∧ g' = sh.keyShareGroup ∧ (g' = GROUP_X25519 ∨ g' = GROUP_SECP256R1) ∧
        g' ≠ g) ∨
     (51 ∉ sh.extTypes ∧ g' = g ∧ sh.cookie.isSome = true))

/--SECONDARY SPEC
T14_no_change
Proved by `LeanTLS.Requirements.T14_no_change`.
-/
def T14_no_change : Prop :=
  ∀ (sid : ByteArray) (g : Nat) (sh : ServerHello) (suites : List Nat)
    (hH : sh.isHRR = true) (hc : checkHelloCommon sid [43, 51, 44] sh suites = none)
    (hsame : (51 ∈ sh.extTypes ∧ sh.keyShareGroup = g) ∨ (51 ∉ sh.extTypes ∧ sh.cookie = none)),
    helloStep sid g none sh suites = .abort 47

/--SECONDARY SPEC
T15_order
Proved by `LeanTLS.Requirements.T15_order`.
-/
def T15_order : Prop :=
  ∀ (ts : List Nat),
    clientRun .waitEE ts = some .connected ↔ ts = [8, 11, 15, 20]

/--SECONDARY SPEC
T15_unexpected
Proved by `LeanTLS.Requirements.T15_unexpected`.
-/
def T15_unexpected : Prop :=
  ∀ (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (f : Flight) (ty : Nat) (b : ByteArray) (h : clientStep f.st ty = none),
    ∃ msg, flightStep s v f ty b = .error (10, msg)

/--SECONDARY SPEC
T15b — the client's view of the server's flight (§4.4.1, §4.5.2, §4.5.3, §4.5.4).
Proved by `LeanTLS.Requirements.T15_flight`.
-/
def T15_flight : Prop :=
  ∀ (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (t0 : ByteArray) (ms : List (Nat × ByteArray)) (f : Flight)
    (h : flightRun s v { transcript := t0 } ms = .ok f) (hc : f.st = .connected),
    ∃ ee cert cv fin, ms = [(8, ee), (11, cert), (15, cv), (20, fin)] ∧
      checkEncryptedExtensions ee = none ∧
      (∃ certs, certificateChain cert = .ok certs ∧ certs ≠ [] ∧ f.certs = certs ∧
        ∀ val, v = some val → ∃ leaf, val certs = .ok leaf ∧ f.leaf = some leaf ∧
          checkCertVerify leaf.key (t0 ++ hsMsg 8 ee ++ hsMsg 11 cert) cv = none) ∧
      fin = finishedVerify s (t0 ++ hsMsg 8 ee ++ hsMsg 11 cert ++ hsMsg 15 cv) ∧
      f.transcript = t0 ++ hsMsg 8 ee ++ hsMsg 11 cert ++ hsMsg 15 cv ++ hsMsg 20 fin

/--SECONDARY SPEC
T16 — Finished verification (§4.5.4).
Proved by `LeanTLS.Requirements.T16_finished`.
-/
def T16_finished : Prop :=
  ∀ (baseKey transcript body : ByteArray),
    (checkFinished baseKey transcript body = none ↔
      body = hmac (expandLabel baseKey "finished" ByteArray.empty 32) (SHA256.hash transcript)) ∧
    (checkFinished baseKey transcript body = none ∨
      checkFinished baseKey transcript body = some 51)

/--SECONDARY SPEC
T17 — CertificateVerify (§4.5.3).
Proved by `LeanTLS.Requirements.T17_certificate_verify`.
-/
def T17_certificate_verify : Prop :=
  ∀ (key : X509.PubKey) (transcript body : ByteArray)
    (th : ByteArray),
    X509.certVerifyContent th =
      ⟨Array.replicate 64 0x20⟩ ++ ofString "TLS 1.3, server CertificateVerify" ++ u8 0 ++ th ∧
    (checkCertVerify key transcript body = none →
      ∃ scheme sig, Parser.run parseCertVerify body = .ok (scheme, sig) ∧
        X509.verifyCertificateVerify key scheme sig (SHA256.hash transcript) = true ∧
        scheme ∈ [0x0403, 0x0503, 0x0804, 0x0805, 0x0806]) ∧
    (checkCertVerify key transcript body = none ∨ checkCertVerify key transcript body = some 51 ∨
      checkCertVerify key transcript body = some 50)

/--SECONDARY SPEC
T18 — the server's Certificate message (§4.5.2, §4.5.2.4).
Proved by `LeanTLS.Requirements.T18_certificate`.
-/
def T18_certificate : Prop :=
  ∀ (body : ByteArray) (certs : List ByteArray)
    (h : certificateChain body = .ok certs),
    certs ≠ [] ∧ ∃ ctx es, Parser.run parseCertificateCtx body = .ok (ctx, es) ∧
      ctx = body.extract 1 (1 + rd8 body 0) ∧ ctx.size = 0 ∧ certs = es.map (·.1) ∧
      ∀ e ∈ es, e.2.size = 0

/--SECONDARY SPEC
T18_empty
Proved by `LeanTLS.Requirements.T18_empty`.
-/
def T18_empty : Prop :=
  ∀ (body : ByteArray) (ctx : ByteArray)
    (hp : Parser.run parseCertificateCtx body = .ok (ctx, [])) (hctx : ctx.size = 0),
    certificateChain body = .error 50

/--SECONDARY SPEC
T18_entry_extension
Proved by `LeanTLS.Requirements.T18_entry_extension`.
-/
def T18_entry_extension : Prop :=
  ∀ (body : ByteArray) (ctx : ByteArray) (es : List (ByteArray × ByteArray))
    (hp : Parser.run parseCertificateCtx body = .ok (ctx, es)) (hctx : ctx.size = 0)
    (he : ∃ e ∈ es, e.2.size ≠ 0),
    certificateChain body = .error 110

/--SECONDARY SPEC
T35 — DER (X.690 §8.1, §10; RFC 5280 §4.1: certificates are DER encoded).
Proved by `LeanTLS.Requirements.T35_der`.
-/
def T35_der : Prop :=
  ∀ (s : List Nat) (v : Der.Value) (r : List Nat),
    (Der.decode s = some v ↔ v.WF ∧ s = v.encode) ∧
    (∀ w : Der.Value, v.WF → w.WF → v.encode = w.encode → v = w) ∧
    Der.readLen (128 :: r) = none ∧
    (∀ k ds, 1 ≤ k ∧ k ≤ 4 → ds.length = k → Der.valB 256 ds < 128 →
      Der.readLen ((128 + k) :: (ds ++ r)) = none) ∧
    (∀ k ds, 1 ≤ k ∧ k ≤ 4 → (0 :: ds).length = k →
      Der.readLen ((128 + k) :: (0 :: ds ++ r)) = none) ∧
    (∀ t, t % 32 = 31 → Der.header (t :: r) = none)

/--SECONDARY SPEC
T36 — the certificate (RFC 5280 §4.1, §4.1.1.2, §4.1.2.5).
Proved by `LeanTLS.Requirements.T36_certificate`.
-/
def T36_certificate : Prop :=
  ∀ (der : ByteArray) (c : X509.Cert) (C : Der.Certificate),
    (Der.parseCertificate (Der.octets der) = some C ↔
      C.WF ∧ (Der.certV C).WF ∧ Der.octets der = (Der.certV C).encode) ∧
    (X509.parse der = .ok c → ∃ C : Der.Certificate, C.WF ∧ (Der.certV C).WF ∧
      Der.octets der = (Der.certV C).encode ∧ Der.octets c.tbs = (Der.tbsV C.tbs).encode ∧
      Der.octets der = [0x30] ++
        Der.encLen (Der.encodeAll [Der.tbsV C.tbs, Der.algV C.sigAlg, Der.bitsV C.sig]).length ++
        Der.octets c.tbs ++ (Der.algV C.sigAlg).encode ++ (Der.bitsV C.sig).encode)

/--SECONDARY SPEC
T37 — extensions fail closed (RFC 5280 §4.2).
Proved by `LeanTLS.Requirements.T37_extensions`.
-/
def T37_extensions : Prop :=
  ∀ (der : ByteArray) (c : X509.Cert) (h : X509.parse der = .ok c),
    ∃ C : Der.Certificate, C.WF ∧ Der.octets der = (Der.certV C).encode ∧
      ∀ e ∈ C.tbs.exts.getD [],
      (e.oid = Der.oidBasicConstraints → ∃ b, (Der.bcV b).WF ∧ e.value = (Der.bcV b).encode) ∧
      (e.oid = Der.oidKeyUsage → ∃ b, Der.KuWF b ∧ (Der.bitsV b).WF ∧ e.value = (Der.bitsV b).encode) ∧
      (e.oid = Der.oidSubjectAltName →
        ∃ l, Der.SanWF l ∧ (Der.sanV l).WF ∧ e.value = (Der.sanV l).encode) ∧
      (e.oid = Der.oidExtKeyUsage →
        ∃ l, Der.EkuWF l ∧ (Der.ekuV l).WF ∧ e.value = (Der.ekuV l).encode) ∧
      (e.oid = Der.oidNameConstraints →
        ∃ n, Der.NConsWF n ∧ (Der.ncV n).WF ∧ e.value = (Der.ncV n).encode)

/--SECONDARY SPEC
T38 — certificate keys (RFC 9846 §4.3.3; RFC 3279 §2.3.1; RFC 5480 §2.1.1).
Proved by `LeanTLS.Requirements.T38_keys`.
-/
def T38_keys : Prop :=
  ∀ (der : ByteArray) (c : X509.Cert) (h : X509.parse der = .ok c),
    (∀ pk, c.key = .rsa pk → ∃ C : Der.Certificate, Der.octets der = (Der.certV C).encode ∧
      C.tbs.spki.alg = ⟨X509.rsaArcs, some Der.nullV⟩ ∧
      C.tbs.spki.key.bytes = (X509.rsaPubV pk.n pk.e).encode ∧
      2 ^ 1023 ≤ pk.n ∧ pk.n < 2 ^ 8192 ∧ 3 ≤ pk.e ∧ pk.e < 2 ^ 32 ∧ pk.e % 2 = 1) ∧
    (∀ cv pt, c.key = .ec cv pt → ∃ C : Der.Certificate, Der.octets der = (Der.certV C).encode ∧
      X509.EcKeyOk C.tbs.spki cv pt)

/--SECONDARY SPEC
T39 — elliptic curve points (RFC 9846 §4.3.8.2, §7.4.2; SEC1 §2.3.3–2.3.4).
Proved by `LeanTLS.Requirements.T39_ec_points`.
-/
def T39_ec_points : Prop :=
  ∀ (b : ByteArray) (q : EC.Curve.Jac) (d : Nat) (z : ByteArray),
    (EC.P256.decodePoint b = some q ↔
      ∃ x y, q = (x, y, 1) ∧ Der.OnCurve EC.P256 x y ∧ b = EC.P256.encodePoint x y) ∧
    (EC.P384.decodePoint b = some q ↔
      ∃ x y, q = (x, y, 1) ∧ Der.OnCurve EC.P384 x y ∧ b = EC.P384.encodePoint x y) ∧
    (EC.p256Shared d b = some z →
      z.size = 32 ∧ ∃ x y, Der.OnCurve EC.P256 x y ∧ b = EC.P256.encodePoint x y)

/--SECONDARY SPEC
T40 — certification path (RFC 5280 §6.1, §4.2.1.9, §4.2.1.10, §4.2.1.12).
Proved by `LeanTLS.Requirements.T40_path`.
-/
def T40_path : Prop :=
  ∀ (roots : List X509.Cert) (chain : List ByteArray) (host : String) (now : Int)
    (leaf : X509.Cert) (h : X509.validate roots chain host now = .ok leaf),
    X509.ValidPath roots now host chain leaf ∧
    ∃ ints : List X509.Cert, (∀ i ∈ ints, X509.CaValid now leaf i) ∧
      ∃ r ∈ roots, r.der = (ints.getLast?.getD leaf).der ∨
        (Der.NameMatch r.subjectName (ints.getLast?.getD leaf).issuerName ∧
          X509.signedBy (ints.getLast?.getD leaf) r.key = true ∧ X509.CaValid now leaf r ∧
          ∀ x ∈ ints.reverse ++ [leaf], X509.NcOk r x)

/--SECONDARY SPEC
T40b — bounded work.
Proved by `LeanTLS.Requirements.T40b_work`.
-/
def T40b_work : Prop :=
  ∀ (roots : List X509.Cert) (chain : List ByteArray) (now : Int) (leaf : X509.Cert),
    X509.sigChecks roots (X509.poolOf chain) now leaf ≤
      (X509.maxPool + 1) * (X509.maxPool + roots.length) ∧
    ∀ x ∈ X509.poolOf chain, ∀ pk, x.key = .rsa pk → Nat.log2 pk.e + 1 ≤ 32 ∧ pk.n < 2 ^ 8192

/--SECONDARY SPEC
T41 — certificate signature algorithms (RFC 9846 §4.5.2.4, §4.3.3, §9.1).
Proved by `LeanTLS.Requirements.T41_sig_algs`.
-/
def T41_sig_algs : Prop :=
  ∀ (der : ByteArray) (c : X509.Cert) (k : X509.PubKey)
    (h : X509.parse der = .ok c),
    (X509.signedBy c k = true → ∃ C : Der.Certificate, Der.octets der = (Der.certV C).encode ∧
      C.sigAlg.oid ∈ X509.sigAlgNames.map (·.1)) ∧
    [1, 2, 840, 113549, 1, 1, 4] ∉ X509.sigAlgNames.map (·.1) ∧
    [1, 2, 840, 113549, 1, 1, 5] ∉ X509.sigAlgNames.map (·.1) ∧
    [1, 2, 840, 10045, 4, 1] ∉ X509.sigAlgNames.map (·.1) ∧
    (∀ hh n, c.sigAlg = X509.OID_RSA_PSS → c.pss = some (hh, n) → n = hh.len)

/--SECONDARY SPEC
T41b — a certificate that does not validate is a bad_certificate (§4.5.2.4).
Proved by `LeanTLS.Requirements.T41b_bad_certificate`.
-/
def T41b_bad_certificate : Prop :=
  ∀ (serverHs : ByteArray) (v : List ByteArray → Except String X509.Cert)
    (f : Flight) (body : ByteArray) (certs : List ByteArray) (e : String)
    (hs : f.st = .waitCertCR) (hc : certificateChain body = .ok certs) (hv : v certs = .error e),
    ∃ m, flightStep serverHs (some v) f 11 body = .error (42, m)

/--SECONDARY SPEC
T53 — the server's certificate list (RFC 9846 §4.5.2).
Proved by `LeanTLS.Requirements.T53_server_identity`.
-/
def T53_server_identity : Prop :=
  ∀ (certPem keyPem : String) (id : Server.Identity)
    (h : Server.Identity.ofPem certPem keyPem = .ok id),
    id.chain = X509.pemCerts certPem ∧ ∃ leafDer leaf, id.chain.head? = some leafDer ∧
      X509.parse leafDer = .ok leaf ∧ id.key.matches leaf.key = true

/--SECONDARY SPEC
T54 — the server certificate is X.509 v3 (RFC 9846 §4.5.2.2).
Proved by `LeanTLS.Requirements.T54_x509v3`.
-/
def T54_x509v3 : Prop :=
  ∀ (roots : List X509.Cert) (chain : List ByteArray) (host : String) (now : Int)
    (leaf : X509.Cert) (h : X509.validate roots chain host now = .ok leaf),
    ∃ leafDer, chain.head? = some leafDer ∧
      ∃ C : Der.Certificate, Der.octets leafDer = (Der.certV C).encode ∧ C.tbs.version = 2

/--SECONDARY SPEC
T19 — extension rules (§4.3, §4.4.1).
Proved by `LeanTLS.Requirements.T19_extensions`.
-/
def T19_extensions : Prop :=
  ∀ (o a t : List Nat),
    (extCheck o a t = none → t.Nodup ∧ ∀ e ∈ t, e ∈ a) ∧
    (¬ t.Nodup → extCheck o a t = some 47) ∧
    (t.Nodup → (∃ e ∈ t, e ∉ a) → (∀ e ∈ t, e ∉ a → e ∉ o) → extCheck o a t = some 110) ∧
    (∀ e ∈ [43, 51] ++ eeAllowed, e ∈ offeredExts)

/--SECONDARY SPEC
T20 — KeyUpdate and other post-handshake messages (§4.7.3, §5.1, §4.7.2, §4.6, §4.2.2).
Proved by `LeanTLS.Requirements.T20_post_handshake`.
-/
def T20_post_handshake : Prop :=
  ∀ (acceptTickets : Bool) (ty : Nat) (body rest : ByteArray),
    (∀ r, postHandshake acceptTickets ty body rest = .keyUpdate r →
      ty = 24 ∧ rest.size = 0 ∧ body.size = 1 ∧
      ((byteAt body 0 = 0 ∧ r = false) ∨ (byteAt body 0 = 1 ∧ r = true))) ∧
    (ty = 24 → rest.size ≠ 0 → postHandshake acceptTickets ty body rest = .fatal 10) ∧
    (ty = 24 → rest.size = 0 → body.size = 1 → byteAt body 0 ≠ 0 → byteAt body 0 ≠ 1 →
      postHandshake acceptTickets ty body rest = .fatal 47) ∧
    (ty ≠ 24 → ¬ (ty = 4 ∧ acceptTickets = true) →
      postHandshake acceptTickets ty body rest = .fatal 10)

/--SECONDARY SPEC
T21 — X25519 shared secret checks (§7.4.2, §4.3.8.2).
Proved by `LeanTLS.Requirements.T21_x25519`.
-/
def T21_x25519 : Prop :=
  ∀ (priv peer z : ByteArray) (h : x25519Shared priv peer = some z),
    peer.size = 32 ∧ z = X25519.x25519 priv peer ∧ z ≠ zeros 32

/--SECONDARY SPEC
T22 — what the client offers (§4.2.2, §4.3.1, §4.3.3, §4.3.8, §9.1, Appendix E.5).
Proved by `LeanTLS.Requirements.T22_client_hello`.
-/
def T22_client_hello : Prop :=
  ∀ (r sid : ByteArray) (g : Nat) (pub : ByteArray) (host : String)
    (cookie : Option ByteArray) (suites : List Nat),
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
        (match cookie with | some c => ext 44 c | none => ByteArray.empty)) ∧
    (∀ s ∈ sigAlgs, 4 ≤ s / 256 ∧ s % 256 ≠ 2) ∧
    sigAlgs = [0x0403, 0x0503, 0x0804, 0x0805, 0x0806, 0x0401, 0x0501, 0x0601] ∧
    (∀ cfg, ∀ s ∈ offeredSuites cfg, s = 0x1303 ∨ s = 0x1301) ∧
    offeredSuites [] = [0x1303, 0x1301]

/--SECONDARY SPEC
T22b — no SNI for IP address literals (RFC 6066 §3, required by §9.2).
Proved by `LeanTLS.Requirements.T22_no_sni_for_ip`.
-/
def T22_no_sni_for_ip : Prop :=
  ∀ (host : String),
    (IP.isIPLiteral host = true → serverNameExt host = ByteArray.empty) ∧
    (IP.isIPLiteral host = false →
      serverNameExt host = ext 0 (vec16 (u8 0 ++ vec16 (ofString host))))

/--SECONDARY SPEC
T23 — what the server accepts (§4.2.1, §4.2.2, §4.3, §4.3.1, §4.3.3, §4.3.8, §4.5.3, §9.2, Appendix E.5).
Proved by `LeanTLS.Requirements.T23_server_accepts`.
-/
def T23_server_accepts : Prop :=
  ∀ (ch : ClientHello) (scheme g : Nat) (k : ByteArray) (sc : Nat)
    (alpn : Bool) (h : serverChoice ch scheme = .accept g k sc alpn),
    0x0304 ∈ ch.versions ∧ (∃ s, pickSuite ch = some s) ∧ scheme ∈ ch.sigAlgs ∧
    sc = scheme ∧ (g, k) ∈ ch.shares ∧ g ∈ ch.groups ∧
    ((g = GROUP_X25519 ∧ k.size = 32) ∨ (g = GROUP_SECP256R1 ∧ k.size = 65)) ∧
    ch.legacyVersion = 0x0303 ∧ ch.compression.toList = [0] ∧ ch.extTypes.Nodup ∧
    13 ∈ ch.extTypes ∧ (41 ∈ ch.extTypes ∨ 10 ∈ ch.extTypes) ∧
    (10 ∈ ch.extTypes ↔ 51 ∈ ch.extTypes) ∧
    (41 ∈ ch.extTypes → ch.extTypes.getLast? = some 41) ∧
    alpn = ch.alpn.contains http11 ∧ (ch.alpn = [] ∨ http11 ∈ ch.alpn)

/--SECONDARY SPEC
T24 — the server's flight (§4.4.1, §4.5.1–§4.5.4, §4.3.3).
Proved by `LeanTLS.Requirements.T24_server_flight`.
-/
def T24_server_flight : Prop :=
  ∀ (secrets : HsSecrets) (t : ByteArray) (chain : List ByteArray)
    (key : Sign.PrivKey) (alpn : Bool) (salt flight t' : ByteArray)
    (h : serverFlight secrets t chain key alpn salt = some (flight, t')),
    ∃ sc sig,
      Sign.certVerify key (SHA256.hash (t ++ encryptedExtensions alpn ++ certificateMsg chain))
        salt = some (sc, sig) ∧
      sc = key.scheme ∧ (sc = 0x0403 ∨ sc = 0x0804) ∧
      flight = encryptedExtensions alpn ++ certificateMsg chain ++ certVerifyMsg sc sig ++
        finishedMsg secrets.serverHs
          (t ++ encryptedExtensions alpn ++ certificateMsg chain ++ certVerifyMsg sc sig) ∧
      t' = t ++ encryptedExtensions alpn ++ certificateMsg chain ++ certVerifyMsg sc sig ++
        finishedMsg secrets.serverHs
          (t ++ encryptedExtensions alpn ++ certificateMsg chain ++ certVerifyMsg sc sig)

/--SECONDARY SPEC
T25 — ServerHello and EncryptedExtensions as sent (§4.2.3, §4.3, §4.3.1, App. E.4).
Proved by `LeanTLS.Requirements.T25_server_hello`.
-/
def T25_server_hello : Prop :=
  ∀ (r sid : ByteArray) (g : Nat) (pub : ByteArray) (suite : Nat)
    (alpn : Bool),
    serverHello r sid g pub suite =
      Record.hsMsg 2 (be16 0x0303 ++ r ++ vec8 sid ++ be16 suite ++ u8 0 ++
        vec16 (ext 43 (be16 0x0304) ++ ext 51 (be16 g ++ vec16 pub))) ∧
    encryptedExtensions alpn =
      Record.hsMsg 8 (vec16 (if alpn then ext 16 (vec16 (vec8 http11)) else ByteArray.empty))

/--SECONDARY SPEC
T26 — the server's message order (§4, §4.5.4, §5.1, Appendix A.2).
Proved by `LeanTLS.Requirements.T26_server_order`.
-/
def T26_server_order : Prop :=
  ∀ (clientHs transcript : ByteArray) (ty : Nat) (body rest : ByteArray),
    (Server.checkFirstMessage ty rest = none ↔ ty = 1 ∧ rest.size = 0) ∧
    (Server.checkClientFinished clientHs transcript ty body rest = none ↔
      ty = 20 ∧ body = finishedVerify clientHs transcript ∧ rest.size = 0) ∧
    (ty ≠ 20 → Server.checkClientFinished clientHs transcript ty body rest = some 10) ∧
    (ty = 20 → body ≠ finishedVerify clientHs transcript →
      Server.checkClientFinished clientHs transcript ty body rest = some 51)

/--SECONDARY SPEC
T23b — the server's refusals (§4.2.2, §4.3.1, §4.3.3, §4.3.9, §9.2, Appendix E.2, E.5).
Proved by `LeanTLS.Requirements.T23b_server_refuses`.
-/
def T23b_server_refuses : Prop :=
  ∀ (ch : ClientHello) (scheme : Nat),
    (ch.legacyVersion ≠ 0x0303 → serverChoice ch scheme = .alert 70) ∧
    (ch.legacyVersion = 0x0303 → 0x0304 ∉ ch.versions → serverChoice ch scheme = .alert 70) ∧
    (ch.legacyVersion = 0x0303 → 0x0304 ∈ ch.versions → ch.compression.toList ≠ [0] →
      serverChoice ch scheme = .alert 47) ∧
    (ch.legacyVersion = 0x0303 → 0x0304 ∈ ch.versions → ch.compression.toList = [0] →
      ch.extTypes.Nodup → 13 ∉ ch.extTypes → serverChoice ch scheme = .alert 109) ∧
    (checkClientHello ch = none → 41 ∈ ch.extTypes → 0x0304 ∈ ch.versions →
      45 ∈ ch.extTypes)

/--SECONDARY SPEC
T23c — the server's alerts (§2.1, §4.2.1, §6).
Proved by `LeanTLS.Requirements.T23c_server_alerts`.
-/
def T23c_server_alerts : Prop :=
  ∀ (ch : ClientHello) (scheme a : Nat)
    (h : serverChoice ch scheme = .alert a),
    a ∈ [70, 47, 109, 40, 120]

/--SECONDARY SPEC
T23c_no_group
Proved by `LeanTLS.Requirements.T23c_no_group`.
-/
def T23c_no_group : Prop :=
  ∀ (ch : ClientHello) (scheme : Nat) (hc : checkClientHello ch = none)
    (hv : 0x0304 ∈ ch.versions) (hs' : ∃ s, pickSuite ch = some s)
    (hsig : scheme ∈ ch.sigAlgs)
    (hno : GROUP_X25519 ∉ ch.groups ∧ GROUP_SECP256R1 ∉ ch.groups),
    serverChoice ch scheme = .alert 40

/--SECONDARY SPEC
T23d — HelloRetryRequest (§4.2.1, §4.2.4, §4.3.8).
Proved by `LeanTLS.Requirements.T23d_hrr`.
-/
def T23d_hrr : Prop :=
  ∀ (ch : ClientHello) (scheme g : Nat) (hc : checkClientHello ch = none)
    (hv : 0x0304 ∈ ch.versions) (hs' : ∃ s, pickSuite ch = some s)
    (hsig : scheme ∈ ch.sigAlgs) (halpn : ch.alpn = [] ∨ http11 ∈ ch.alpn)
    (hg : pickGroup ch = some g)
    (hno : ∀ s ∈ ch.shares, s.1 ≠ GROUP_X25519 ∧ s.1 ≠ GROUP_SECP256R1),
    serverChoice ch scheme = .retry g

/--SECONDARY SPEC
T23d_retry_only
Proved by `LeanTLS.Requirements.T23d_retry_only`.
-/
def T23d_retry_only : Prop :=
  ∀ (ch : ClientHello) (scheme g : Nat) (h : serverChoice ch scheme = .retry g),
    checkClientHello ch = none ∧ 0x0304 ∈ ch.versions ∧ (∃ s, pickSuite ch = some s) ∧
    scheme ∈ ch.sigAlgs ∧ (ch.alpn = [] ∨ http11 ∈ ch.alpn) ∧ pickGroup ch = some g ∧
    g ∈ ch.groups ∧ (g = GROUP_X25519 ∨ g = GROUP_SECP256R1) ∧
    ∀ s ∈ ch.shares, s.1 ≠ GROUP_X25519 ∧ s.1 ≠ GROUP_SECP256R1

/--SECONDARY SPEC
T23e — the second ClientHello (§4.2.2, §4.2.4, §4.3.8, §4.3.10).
Proved by `LeanTLS.Requirements.T23e_second_hello`.
-/
def T23e_second_hello : Prop :=
  ∀ (ch : ClientHello) (group scheme g : Nat) (k : ByteArray) (sc : Nat)
    (alpn : Bool) (h : serverChoice2 ch group scheme = .accept g k sc alpn),
    g = group ∧ ch.shares.map (·.1) = [group] ∧ 42 ∉ ch.extTypes ∧
    serverChoice ch scheme = .accept g k sc alpn

/--SECONDARY SPEC
T23f — early data the server does not accept (§4.3.10).
Proved by `LeanTLS.Requirements.T23f_skip_early`.
-/
def T23f_skip_early : Prop :=
  ∀ (offered : Bool) (skipped len err n : Nat)
    (h : Server.skipEarly offered skipped len err = some n),
    offered = true ∧ err = 20 ∧ n = skipped + len ∧ n ≤ Server.maxEarlySkip

/--SECONDARY SPEC
T23f_no_skip
Proved by `LeanTLS.Requirements.T23f_no_skip`.
-/
def T23f_no_skip : Prop :=
  ∀ (skipped len err : Nat),
    Server.skipEarly false skipped len err = none

/--SECONDARY SPEC
T25b — the HelloRetryRequest as sent (§4.2.3, §4.2.4).
Proved by `LeanTLS.Requirements.T25b_hello_retry`.
-/
def T25b_hello_retry : Prop :=
  ∀ (sid : ByteArray) (g suite : Nat),
    helloRetryRequest sid g suite =
      Record.hsMsg 2 (be16 0x0303 ++ hrrRandom ++ vec8 sid ++ be16 suite ++
        u8 0 ++ vec16 (ext 43 (be16 0x0304) ++ ext 51 (be16 g)))

/--SECONDARY SPEC
T27 — the alerts LeanTLS sends (§6, §6.2, §4.7.2).
Proved by `LeanTLS.Requirements.T27_alerts`.
-/
def T27_alerts : Prop :=
  ∀ (a : Nat) (ha : a < 256) (body rest : ByteArray),
    ((alertBody a).size = 2 ∧ rd8 (alertBody a) 0 = (if a = 0 ∨ a = 90 then 1 else 2) ∧
      rd8 (alertBody a) 1 = a) ∧
    alertRecord none a = some (if a = 90 then plainAlert a ++ plainAlert 0 else plainAlert a, none) ∧
    plainAlert a = u8 21 ++ be16 0x0303 ++ be16 2 ++ alertBody a ∧
    postHandshake true 13 body rest = .fatal 10 ∧
    readOutcome (.fatal a) = .fail s!"TLS: {alertName a}" (some a)

open Model in
/--SECONDARY SPEC
T28 — one engine; the binaries run it; nothing persists between connections.
Proved by `LeanTLS.Requirements.T28_engine`.
-/
def T28_engine : Prop :=
  ∀ {α : Type} (c : Conn) (sc : Server.Conn) (data : ByteArray) (req : Bool) (p : Prog α) (w : World)
    (host : String) (roots : List X509.Cert) (ins : Bool) (ms total : Nat) (su : List Nat) (s : St)
    (pick : Option String → List Server.Identity),
    c.write data = (writeOp data).interp c.effects ∧ c.keyUpdate req = (keyUpdateOp req).interp c.effects ∧
    sc.write data = (writeOp data).interp sc.effects ∧ sc.keyUpdate req = (keyUpdateOp req).interp sc.effects ∧
    sc.close = closeOp.interp sc.effects ∧
    run p w = ((p.interp modelEffects).run w).run ∧
    run (clientConnect host roots ins ms total su) { w with st := s } = run (clientConnect host roots ins ms total su) w ∧
    run (Server.serverAccept pick ms) { w with st := s } = run (Server.serverAccept pick ms) w

open Model in
/--SECONDARY SPEC
T29 — the client's flights
Proved by `LeanTLS.Requirements.T29_flights`.
-/
def T29_flights : Prop :=
  ∀ (host : String) (roots : List X509.Cert) (ins : Bool) (ms total : Nat) (su : List Nat) (w : World)
    (dl : Int) (random sid ch : ByteArray) (share : ByteArray × (ByteArray → Option ByteArray))
    (sh1 : ServerHello) (body1 : ByteArray) (g : Nat) (cookie : Option ByteArray),
    (∃ rest ds, (run (clientConnect host roots ins ms total su) w).2.out =
      w.out ++ chRecord true (clientHello (seg w.tape w.pos 32) (seg w.tape (w.pos + 32) 32)
        (GROUP_X25519, (keyShare GROUP_X25519 (seg w.tape (w.pos + 32 + 32) 32)).1) host none su) :: rest ∧
      (run (clientConnect host roots ins ms total su) w).2.draws =
        w.draws ++ [(w.pos, 32), (w.pos + 32, 32), (w.pos + 32 + 32, 32)] ++ ds) ∧
    (∃ rest, (run (clientRetry host roots ins ms dl random sid ch share sh1 body1 g cookie su) w).2.out =
      w.out ++ ccsRecord :: chRecord false (clientHello random sid
        (if g = GROUP_X25519 then (GROUP_X25519, share.1) else (g, (keyShare g (seg w.tape w.pos 32)).1))
        host cookie su) :: rest)

open Model in
/--SECONDARY SPEC
T30 — fresh randomness
Proved by `LeanTLS.Requirements.T30_random`.
-/
def T30_random : Prop :=
  ∀ {α : Type} (p : Prog α) (w : World) (t : Nat → UInt8) (ht : ∀ i, w.pos ≤ i → t i = w.tape i),
    (∃ ds, (run p w).2.draws = w.draws ++ ds ∧ (∀ x ∈ ds, w.pos ≤ x.1 ∧ x.1 + x.2 ≤ (run p w).2.pos) ∧
      ds.Pairwise (fun x y => x.1 + x.2 ≤ y.1)) ∧
    (run p { w with tape := t }).1 = (run p w).1

open Model in
/--SECONDARY SPEC
T31 — keys and sequence numbers over whole connections
Proved by `LeanTLS.Requirements.T31_seal_inv`.
-/
def T31_seal_inv : Prop :=
  ∀ (pre data : ByteArray) (req t : Bool) (ms : Nat) (total : Option Nat)
    (host roots ins dl g so tr sc sh shb) (w w' : World) (info : ClientInfo) (hf : w.st.failed = false)
    (h : run (clientKeys host roots ins ms dl g so tr sc sh shb) w = (.ok info, w')),
    (Pres (SealInv pre) (writeOp data) ∧ Pres (SealInv pre) (keyUpdateOp req) ∧
      Pres (SealInv pre) closeOp ∧ Pres (SealInv pre) (readOp t ms total)) ∧
    ∃ (shared : ByteArray) (a : AuthFlight), so sh.keyShare = some shared ∧
      (∃ out d', Dir.sendStep 22 (clientFinalFlight (handshakeSecrets shared (tr ++ hsMsg 2 shb)).clientHs a)
          (Dir.ofSecret (handshakeSecrets shared (tr ++ hsMsg 2 shb)).clientHs (suiteKeyLen sh.cipherSuite)) = (some out, d') ∧
        w'.out = w.out ++ (if sc then [] else [ccsRecord]) ++ [out]) ∧
      (a.certReq = none → w'.out = w.out ++ (if sc then [] else [ccsRecord]) ++
        [sealedRun (handshakeSecrets shared (tr ++ hsMsg 2 shb)).clientHs (suiteKeyLen sh.cipherSuite) 0
          [(22, hsMsg 20 (finishedVerify (handshakeSecrets shared (tr ++ hsMsg 2 shb)).clientHs a.f.transcript))]]) ∧
      w'.st.wr = some (Dir.ofSecret (appSecrets (handshakeSecrets shared (tr ++ hsMsg 2 shb)).master a.f.transcript).1 (suiteKeyLen sh.cipherSuite)) ∧
      w'.st.rd = Dir.ofSecret (appSecrets (handshakeSecrets shared (tr ++ hsMsg 2 shb)).master a.f.transcript).2 (suiteKeyLen sh.cipherSuite)

open Model in
/--SECONDARY SPEC
T32 — KeyUpdate
Proved by `LeanTLS.Requirements.T32_key_update`.
-/
def T32_key_update : Prop :=
  ∀ (req : Bool) (sec : ByteArray) (kl : Nat) (n : Nat) (w : World) (hf : w.st.failed = false)
    (hwr : w.st.wr = some (dirAt sec kl n)) (hn : n < keyRecordLimit) (hku : w.st.kuSent < maxKeyUpdates)
    (t : Bool) (k : Nat) (body rest : ByteArray)
    (hp : parseHs w.st.hsbuf = some (24, body, rest)) (hk : postHandshake t 24 body rest = .keyUpdate req),
    run (keyUpdateOp req) w = (.ok (), { w with
      out := w.out ++ [sealedRun sec kl n [(22, hsMsg 24 (u8 (if req && !w.st.kuRequested then 1 else 0)))]]
      st := { w.st with wr := some (dirAt (nextTrafficSecret sec) kl 0), kuSent := w.st.kuSent + 1,
                        kuRequested := w.st.kuRequested || (req && !w.st.kuRequested) } }) ∧
    run (onKeyUpdate req) w = (.ok (), { w with
      out := w.out ++ (if req && decide (w.st.kuSent < maxKeyUpdates) then
        [sealedRun sec kl n [(22, hsMsg 24 (u8 0))]] else [])
      st := { w.st with
        rd := w.st.rd.next
        kuRequested := false
        wr := some (if req && decide (w.st.kuSent < maxKeyUpdates) then
          dirAt (nextTrafficSecret sec) kl 0 else dirAt sec kl n)
        kuSent := if req && decide (w.st.kuSent < maxKeyUpdates) then w.st.kuSent + 1
          else w.st.kuSent } }) ∧
    run (handlePost t (k + 1)) w =
      run (onKeyUpdate req >>= fun _ => handlePost t k) { w with st := { w.st with hsbuf := rest } }

open Model in
/--SECONDARY SPEC
T33 — alerts, close, failure, end of data, deadlines
Proved by `LeanTLS.Requirements.T33_deadline`.
-/
def T33_deadline : Prop :=
  ∀ {α : Type} (a : Nat) (sec : ByteArray) (kl : Nat) (n : Nat) (w : World) (hf : w.st.failed = false)
    (hwr : w.st.wr = some (dirAt sec kl n)) (hn : n < keyRecordLimit) (ha : a ≠ 90) (data : ByteArray) (req t : Bool) (ms : Nat)
    (total : Option Nat) (dl : Option Int) (host : String) (roots : List X509.Cert) (ins : Bool) (su : List Nat) (d : Int)
    (p : Prog α) (hg : Good (some d) none p) (hc : ∀ i, w.ticks ≤ i → d ≤ w.clock i),
    run (markFailed (some a)) w = (.ok (), { w with
      out := w.out ++ [sealedRun sec kl n [(21, alertBody a)]]
      st := { w.st with failed := true, wr := some (dirAt sec kl (n + 1)) } }) ∧
    run closeOp w = (.ok (), { w with
      out := w.out ++ [sealedRun sec kl n [(21, alertBody 0)]]
      st := { w.st with wr := some (dirAt sec kl (n + 1)) } }) ∧
    (∀ w : World, w.st.failed = true →
      (run (writeOp data) w).2.out = w.out ∧ (run (keyUpdateOp req) w).2.out = w.out ∧
      (run closeOp w).2.out = w.out ∧ (run (readOp t ms total) w).2.out = w.out) ∧
    (∀ k (w w' : World), run (readLoop t ms dl k) w = (.ok .eod, w') →
      w'.st.closed = true ∧ (w.st.closed = true ∨
        ∃ d p ty hdr body, readStep d p (some (ty, hdr, body)) = .closeNotify)) ∧
    (∀ k (w : World), w.st.failed = false → w.st.closed = true → run (readLoop t ms dl (k + 1)) w = (.ok .eod, w)) ∧
    Good (some d) none (clientStart host roots ins ms d su) ∧
    (run p w).2.recvs = w.recvs

open Model in
/--SECONDARY SPEC
T34 — every record sent is well-formed
Proved by `LeanTLS.Requirements.T34_records`.
-/
def T34_records : Prop :=
  ∀ {α : Type} (host : String) (roots : List X509.Cert) (ins : Bool) (ms total : Nat) (su : List Nat)
    (pick : Option String → List Server.Identity) (data : ByteArray) (req t : Bool) (tot : Option Nat)
    (p : Prog α) (dl : Option Int) (l : Option Int) (hp : Good dl l p) (w : World)
    (ty n : Nat) (v v' frag rest : ByteArray) (hty : ty < 256) (hv : v.size = 2)
    (hv' : v'.size = 2) (hf : frag.size = n) (hn : n < 65536),
    Good none none (clientConnect host roots ins ms total su) ∧ Good none none (Server.serverAccept pick ms) ∧
    Good none none (writeOp data) ∧ Good none none (readOp t ms tot) ∧
    Good none none (keyUpdateOp req) ∧ Good none none closeOp ∧
    (∃ new, (run p w).2.out = w.out ++ new ∧ ∀ b ∈ new, Wire b) ∧
    (takeRecord (u8 ty ++ v ++ be16 n ++ frag ++ rest)).map
        (fun p => (p.1.map fun r => (r.1, r.2.2), p.1.toBool, if p.1.toBool then p.2 else .empty)) =
      (takeRecord (u8 ty ++ v' ++ be16 n ++ frag ++ rest)).map
        (fun p => (p.1.map fun r => (r.1, r.2.2), p.1.toBool, if p.1.toBool then p.2 else .empty))

/--SECONDARY SPEC
T49 — AES-128 (FIPS 197), the block cipher of TLS_AES_128_GCM_SHA256 (§9.1, Appendix B.4).
Proved by `LeanTLS.Requirements.T49_aes`.
-/
def T49_aes : Prop :=
  ∀ (b : UInt8),
    AES.sbox b = AES.affine (AES.ginv b) ∧ AES.sboxCT b = AES.sbox b ∧
    AES.xtimeCT b = AES.xtime b ∧
    (b ≠ 0 → AES.gmul b (AES.ginv b) = 1) ∧ AES.ginv 0 = 0 ∧
    AES.xtime b = AES.gmul b 2 ∧ (AES.xtime b ^^^ b) = AES.gmul b 3 ∧
    (∀ k x, (AES.encrypt k x).size = 16) ∧
    AES.encrypt (ofHex "2b7e151628aed2a6abf7158809cf4f3c") (ofHex "3243f6a8885a308d313198a2e0370734") =
      ofHex "3925841d02dc09fbdc118597196a0b32" ∧
    AES.encrypt (ofHex "000102030405060708090a0b0c0d0e0f") (ofHex "00112233445566778899aabbccddeeff") =
      ofHex "69c4e0d86a7b0430d8cdb78070b4c55a"

/--SECONDARY SPEC
T50 — AES-128-GCM as the record layer's AEAD (§5.2, Appendix B.4; SP 800-38D).
Proved by `LeanTLS.Requirements.T50_gcm`.
-/
def T50_gcm : Prop :=
  ∀ (k n a m c : ByteArray) (hk : k.size = 16),
    (∀ x y, GCM.gfmulFast x y = GCM.gfmul x y) ∧
    AEAD.sealMsg k n a m = (GCM.encrypt k n a m).1 ++ (GCM.encrypt k n a m).2 ∧
    AEAD.openMsg k n a c = (if c.size < 16 then none else
      GCM.decrypt k n a (c.extract 0 (c.size - 16)) (c.extract (c.size - 16) c.size)) ∧
    AEAD.openMsg k n a (AEAD.sealMsg k n a m) = some m ∧
    GCM.decrypt k n a (GCM.encrypt k n a m).1 (GCM.encrypt k n a m).2 = some m ∧
    (∀ t, t.size = 16 → ((AEAD.openMsg k n a (c ++ t)).isSome ↔ t = GCM.tag k n a c)) ∧
    (n.size = 12 → GCM.j0 (GCM.hashKey k) n = n ++ beN 4 1) ∧
    GCM.encrypt Spec.AESGCM.k3 (ofHex "cafebabefacedbaddecaf888") Spec.AESGCM.a4 Spec.AESGCM.p4 =
      (ofHex ("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e" ++
              "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091"),
       ofHex "5bc94fbc3221a5db94fae95ae7121a47")

/--SECONDARY SPEC
T51 — cipher suite negotiation with both suites (§4.2.1, §4.2.2, §4.2.3, §4.2.4, §9.1).
Proved by `LeanTLS.Requirements.T51_suites`.
-/
def T51_suites : Prop :=
  ∀ (cfg suites : List Nat) (sid : ByteArray) (g : Nat) (hrr : Option ServerHello)
    (sh : ServerHello) (ch ch' : ClientHello) (scheme suite : Nat),
    (∀ s ∈ offeredSuites cfg, s = TLS_CHACHA20_POLY1305_SHA256 ∨ s = TLS_AES_128_GCM_SHA256) ∧
    offeredSuites [] = [TLS_CHACHA20_POLY1305_SHA256, TLS_AES_128_GCM_SHA256] ∧
    offeredSuites [TLS_AES_128_GCM_SHA256] = [TLS_AES_128_GCM_SHA256] ∧
    (helloStep sid g hrr sh suites = .proceed → sh.cipherSuite ∈ suites) ∧
    suiteKeyLen TLS_AES_128_GCM_SHA256 = 16 ∧ suiteKeyLen TLS_CHACHA20_POLY1305_SHA256 = 32 ∧
    (∀ s, pickSuite ch = some s → s ∈ ch.suites ∧
      (s = TLS_CHACHA20_POLY1305_SHA256 ∨
        (s = TLS_AES_128_GCM_SHA256 ∧ TLS_CHACHA20_POLY1305_SHA256 ∉ ch.suites))) ∧
    (ch.suites.filter (· ∈ supportedSuites) = ch'.suites.filter (· ∈ supportedSuites) →
      pickSuite ch = pickSuite ch') ∧
    (checkClientHello ch = none → 0x0304 ∈ ch.versions →
      (∀ s ∈ supportedSuites, s ∉ ch.suites) → serverChoice ch scheme = .alert 40) ∧
    (checkRetrySuite suite ch = none ↔ pickSuite ch = some suite)

/--SECONDARY SPEC
T52 — the record layer with either suite (§5.2, §5.3, §5.5, §7.3, Appendix B.4).
Proved by `LeanTLS.Requirements.T52_record`.
-/
def T52_record : Prop :=
  ∀ (sec : ByteArray) (suite : Nat) (d d' : Dir) (ty : UInt8) (c r : ByteArray)
    (h : d.seal ty c = some (r, d')),
    (Dir.ofSecret sec (suiteKeyLen suite)).keys.key.size = suiteKeyLen suite ∧
    (Dir.ofSecret sec (suiteKeyLen suite)).keys.iv.size = 12 ∧
    (Dir.ofSecret sec (suiteKeyLen suite)).seq = 0 ∧
    d.next.keys.key.size = d.keys.key.size ∧ d.next.seq = 0 ∧ d.next.keys.iv.size = 12 ∧
    (d.keys.key.size = 16 →
      r = header (c.size + 17) ++
        ((GCM.encrypt d.keys.key (nonce d.keys.iv d.seq) (header (c.size + 17)) (inner c ty 0)).1 ++
         (GCM.encrypt d.keys.key (nonce d.keys.iv d.seq) (header (c.size + 17)) (inner c ty 0)).2)) ∧
    (d.keys.key.size = 32 →
      r = header (c.size + 17) ++
        (ChaCha20.encrypt d.keys.key 1 (nonce d.keys.iv d.seq) (inner c ty 0) ++
          AEAD.chachaTag d.keys.key (nonce d.keys.iv d.seq) (header (c.size + 17))
            (ChaCha20.encrypt d.keys.key 1 (nonce d.keys.iv d.seq) (inner c ty 0)))) ∧
    (∀ k n a m, (AEAD.sealMsg k n a m).size = m.size + 16) ∧
    (ty ≠ 0 → c.size ≤ maxPlaintextLen → ((ty = 21 ∨ ty = 22) → c.size ≠ 0) →
      openChecked d.keys.key d.keys.iv d.seq (r.extract 0 5) (r.extract 5 r.size) = .ok (c, ty))

/--SECONDARY SPEC
T59 — the AEADs and the tag comparison.
Proved by `LeanTLS.Requirements.T59_aead_trace`.
-/
def T59_aead_trace : Prop :=
  ∀ (a b a' b' key key' msg msg' w w' x x' icb icb' : ByteArray) (h h' n : Nat),
    ctEq a b = Id.run (ctEqM a b) ∧ Poly1305.macFast key msg = Id.run (Poly1305.macFastM key msg) ∧
    AES.cipherW w x = Id.run (AES.cipherM w x) ∧ GCM.ghash h x = Id.run (GCM.ghashM h x) ∧
    GCM.keystream key icb n = Id.run (GCM.keystreamM key icb n) ∧
    (a.size = a'.size → b.size = b'.size →
      Leak.trace (ctEqM (m := Leak.Rec) a b) = Leak.trace (ctEqM (m := Leak.Rec) a' b')) ∧
    (msg.size = msg'.size → Leak.trace (Poly1305.macFastM (m := Leak.Rec) key msg) =
      Leak.trace (Poly1305.macFastM (m := Leak.Rec) key' msg')) ∧
    Leak.trace (AES.cipherM (m := Leak.Rec) w x) = Leak.trace (AES.cipherM (m := Leak.Rec) w' x') ∧
    Leak.trace (AES.keyExpansionM (m := Leak.Rec) key) =
      Leak.trace (AES.keyExpansionM (m := Leak.Rec) key') ∧
    Leak.trace (GCM.keystreamM (m := Leak.Rec) key icb n) =
      Leak.trace (GCM.keystreamM (m := Leak.Rec) key' icb' n) ∧
    (x.size = x'.size →
      Leak.trace (GCM.ghashM (m := Leak.Rec) h x) = Leak.trace (GCM.ghashM (m := Leak.Rec) h' x'))

/--SECONDARY SPEC
T60 — elliptic-curve secrets (the `Nat` reference code).
Proved by `LeanTLS.Requirements.T60_ecc_trace`.
-/
def T60_ecc_trace : Prop :=
  ∀ (c : EC.Curve) (k u k' u' : Nat) (pt pt' : EC.Curve.Jac),
    X25519.ladderXZ k u = Id.run (X25519.ladderXZM k u) ∧
    c.smulFixed k pt = Id.run (c.smulFixedM k pt) ∧ c.smul k pt = Id.run (c.smulM k pt) ∧
    Leak.trace (X25519.ladderXZM (m := Leak.Rec) k u) =
      Leak.trace (X25519.ladderXZM (m := Leak.Rec) k' u') ∧
    Leak.trace (c.smulFixedM (m := Leak.Rec) k pt) = Leak.trace (c.smulFixedM (m := Leak.Rec) k' pt') ∧
    Leak.trace (c.smulM (m := Leak.Rec) 2 pt) ≠ Leak.trace (c.smulM (m := Leak.Rec) 3 pt)

/--SECONDARY SPEC
T61 — RSA private exponentiation.
Proved by `LeanTLS.Requirements.T61_rsa_trace`.
-/
def T61_rsa_trace : Prop :=
  ∀ (b e m b' e' m' n d x u : Nat),
    RSA.powModCT b e m = Id.run (RSA.powModCTM b e m) ∧ RSA.powModCT b e m = b ^ e % m ∧
    (Nat.log2 e = Nat.log2 e' →
      Leak.trace (RSA.powModCTM (μ := Leak.Rec) b e m) =
        Leak.trace (RSA.powModCTM (μ := Leak.Rec) b' e' m')) ∧
    Sign.blindedPow n d x u = (let t := RSA.powModCT u d n
      match Sign.modInv t n with
      | some ti => if t * ti % n == 1 then RSA.powModCT (u * x % n) d n * ti % n
          else RSA.powModCT x d n
      | none => RSA.powModCT x d n) ∧
    Sign.blindedPow n d x u = x ^ d % n

/--SECONDARY SPEC
T62 — SHA-256, SHA-384 and SHA-512 are FIPS 180-4's (FIPS 180-4 §5, §6.2, §6.4, §6.5).
Proved by `LeanTLS.Requirements.T62_sha2`.
-/
def T62_sha2 : Prop :=
  ∀ (m : ByteArray),
    (SHA256.hash m).data.toList = Spec.SHA2.sha256 m.data.toList ∧
    (SHA512.hash384 m).data.toList = Spec.SHA2.sha384 m.data.toList ∧
    (SHA512.hash512 m).data.toList = Spec.SHA2.sha512 m.data.toList

/--SECONDARY SPEC
T63 — RSA signature verification is RFC 8017's (§8.1.2, §8.2.2, §9.1, §9.2, §B.2.1).
Proved by `LeanTLS.Requirements.T63_rsa_verify`.
-/
def T63_rsa_verify : Prop :=
  ∀ (pk : RSA.PublicKey) (h : RSA.Hash) (sLen : Nat) (msg sig : ByteArray),
    (RSA.verifyPkcs1 pk h msg sig = true ↔
      Spec.PKCS1.Pkcs1Valid pk.n pk.e (Spec.RSAProps.hashAlg h) msg.data.toList sig.data.toList) ∧
    (RSA.verifyPssSalt pk h sLen msg sig = true ↔
      Spec.PKCS1.PssValid pk.n pk.e (Spec.RSAProps.hashAlg h) sLen msg.data.toList sig.data.toList)

/--SECONDARY SPEC
T64 — ECDSA verification on P-256, P-384 and P-521 (SEC 1 §4.1.4, FIPS 186-5 §6.4.2, SEC 1 §2.2.1, §2.3.3–2.3.4, RFC 5480 §2.2, RFC 3279 §2.2.3).
Proved by `LeanTLS.Requirements.T64_ecdsa`.
-/
def T64_ecdsa : Prop :=
  ∀ (pub : ByteArray) (h : RSA.Hash) (msg sig : ByteArray),
    (EC.verifyDer EC.P256 pub h msg sig = true ↔
      X509.EcdsaValid CurveSpec.P256 32 pub sig (X509.hashOf h msg)) ∧
    (EC.verifyDer EC.P384 pub h msg sig = true ↔
      X509.EcdsaValid CurveSpec.P384 48 pub sig (X509.hashOf h msg)) ∧
    (Pratt.Fermat EC.P521.n →
      (EC.verifyDer EC.P521 pub h msg sig = true ↔
        X509.EcdsaValid CurveSpec.P521 66 pub sig (X509.hashOf h msg)))

/--SECONDARY SPEC
T65 — PEM bundles and base64 (RFC 7468 §2–3, §5.2; RFC 4648 §4).
Proved by `LeanTLS.Requirements.T65_pem`.
-/
def T65_pem : Prop :=
  ∀ (pem : String) (ds : List ByteArray),
    (∀ s b : List UInt8, Pem.decode s = some b ↔ s = Spec.Pem.encode b) ∧
    (X509.pemCertsE pem = .ok ds ↔
      ∃ segs : List Spec.Pem.Seg, (∀ x ∈ segs, x.WF) ∧
        (Pem.splitLF pem.toUTF8.toList).map Pem.stripCR = segs.flatMap Spec.Pem.Seg.lines ∧
        ds = ((Spec.Pem.blocksOf segs).filter (·.1 == "CERTIFICATE".toUTF8.toList)).map
          fun p => ⟨p.2.toArray⟩) ∧
    Spec.Pem.joinLF (Pem.splitLF pem.toUTF8.toList) = pem.toUTF8.toList

/--SECONDARY SPEC
T67 — private keys (RFC 8017 A.1.2, RFC 5915 §3, RFC 5208 §5 / RFC 5958 §2).
Proved by `LeanTLS.Requirements.T67_private_keys`.
-/
def T67_private_keys : Prop :=
  ∀ (b : ByteArray) (pem : String) (k : Sign.PrivKey),
    (Sign.parseRsa b = .ok k → ∃ v : Der.RsaPriv, (Der.rsaPrivV v).WF ∧
      Der.octets b = (Der.rsaPrivV v).encode ∧ k = .rsa v.n v.e v.d v.p v.q ∧ Sign.crtOk v = true ∧
      k.KeyOk) ∧
    (Sign.parseSec1 b = .ok k → ∃ (v : Der.EcPriv) (q : ByteArray), v.WF ∧ (Der.ecPrivV v).WF ∧
      Der.octets b = (Der.ecPrivV v).encode ∧ v.key.length = 32 ∧
      (v.curve = none ∨ v.curve = some Der.oidP256) ∧ k = .ec (Der.toBytes v.key) q ∧
      k.KeyOk ∧ (v.pub = none ∨ v.pub = some ⟨0, Der.octets q⟩)) ∧
    (Sign.parsePkcs8 b = .ok k → ∃ v : Der.Pkcs8, v.WF ∧ (Der.pkcs8V v).WF ∧
      Der.octets b = (Der.pkcs8V v).encode ∧
      ((v.alg = Der.rsaAlg ∧ Sign.rsaKeyOfDer v.key = .ok k) ∨
       (v.alg = Der.ecP256Alg ∧ Sign.ecKeyOfDer v.key = .ok k))) ∧
    (Sign.parsePrivateKeyPem pem = .ok k → ∃ bs, Pem.parse pem.toUTF8.toList = some bs ∧
      bs.filterMap (fun p => Sign.keyOfBlock p.1 ⟨p.2.toArray⟩) = [.ok k])

/--SECONDARY SPEC
T66 — distinguished-name matching and name constraints along the path (RFC 5280 §7.1, §6.1.3 (b),(c), §4.2.1.10).
Proved by `LeanTLS.Requirements.T66_names`.
-/
def T66_names : Prop :=
  ∀ (roots : List X509.Cert) (chain : List ByteArray) (host : String) (now : Int)
    (leaf : X509.Cert) (h : X509.validate roots chain host now = .ok leaf),
    (∀ n₁ n₂ : Der.Name, Der.nameMatch n₁ n₂ = true ↔ Der.NameMatch n₁ n₂) ∧
    ∃ ints : List X509.Cert, X509.PathUp roots now leaf [] leaf 0 ints ∧
      ∀ (k : Nat) (hk : k < ints.length), ∀ x ∈ (ints.take k).reverse ++ [leaf],
        X509.NcOk ints[k] x

/--SECONDARY SPEC
T68 — every certificate signature path building accepts is a valid signature (RFC 5280 §6.1.3 (a)(1), RFC 8017 §8.1.2, §8.2.2, SEC 1 §4.1.4, RFC 4055 §5, RFC 5758 §3.2).
Proved by `LeanTLS.Requirements.T68_cert_signatures`.
-/
def T68_cert_signatures : Prop :=
  ∀ (c : X509.Cert) (k : X509.PubKey) (h : X509.signedBy c k = true),
    (∃ pk hh sLen, k = .rsa pk ∧ c.sigAlg = X509.OID_RSA_PSS ∧ c.pss = some (hh, sLen) ∧
      Spec.PKCS1.PssValid pk.n pk.e (Spec.RSAProps.hashAlg hh) sLen
        (Spec.RSAProps.toL c.tbs) (Spec.RSAProps.toL c.signature)) ∨
    (∃ pk hh, k = .rsa pk ∧ (c.sigAlg, hh) ∈ X509.rsaSigAlgs ∧
      Spec.PKCS1.Pkcs1Valid pk.n pk.e (Spec.RSAProps.hashAlg hh)
        (Spec.RSAProps.toL c.tbs) (Spec.RSAProps.toL c.signature)) ∨
    (∃ cv pt hh, k = .ec cv pt ∧ (c.sigAlg, hh) ∈ X509.ecSigAlgs ∧
      ((cv = X509.OID_P256 ∧ X509.EcdsaValid CurveSpec.P256 32 pt c.signature (X509.hashOf hh c.tbs)) ∨
       (cv = X509.OID_P384 ∧ X509.EcdsaValid CurveSpec.P384 48 pt c.signature (X509.hashOf hh c.tbs)) ∨
       (cv = X509.OID_P521 ∧ (Pratt.Fermat EC.P521.n →
          X509.EcdsaValid CurveSpec.P521 66 pt c.signature (X509.hashOf hh c.tbs)))))

end LeanTLS.Requirements.Spec
