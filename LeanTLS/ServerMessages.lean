import LeanTLS.Messages
import LeanTLS.ExtBlock
import LeanTLS.KeySchedule
import LeanTLS.Sign
/-!
# TLS 1.3 server side: ClientHello parsing, negotiation, server messages (pure)

The server mirrors the client: cipher suites TLS_CHACHA20_POLY1305_SHA256 and
TLS_AES_128_GCM_SHA256 (the first in `supportedSuites` the client offers, `pickSuite`), key exchange
X25519 or P-256, certificates with ECDSA P-256 or RSA keys (signed with
`ecdsa_secp256r1_sha256` / `rsa_pss_rsae_sha256`), ALPN `http/1.1`. A HelloRetryRequest is sent
when the client lists X25519 or P-256 in supported_groups but sent no share for either
(`negotiate` → `retry`, §4.1.1); the server keeps its state on the connection, so it sends no
cookie. No session resumption, no 0-RTT (offered early data is skipped, §4.2.10), no client
certificates.
-/
namespace LeanTLS.TLS13
open Parser

structure ClientHello where
  random : ByteArray
  sessionId : ByteArray
  suites : List Nat
  versions : List Nat := []
  groups : List Nat := []
  shares : List (Nat × ByteArray) := []
  sigAlgs : List Nat := []
  /-- signature_algorithms_cert (§4.2.3), if the client sent it. -/
  sigAlgsCert : Option (List Nat) := none
  serverName : Option String := none
  alpn : List ByteArray := []
  /-- `ClientHello.legacy_version`. -/
  legacyVersion : Nat := 0x0303
  /-- `legacy_compression_methods` (the vector's contents). -/
  compression : ByteArray := ByteArray.empty
  /-- Extension types in the order received (duplicates kept). -/
  extTypes : List Nat := []

def keyShareEntry : Parser (Nat × ByteArray) := do
  let g ← n16
  let l ← n16
  let k ← bytes l
  pure (g, k)

def serverNameEntry : Parser (Nat × ByteArray) := do
  let ty ← n8
  let l ← n16
  let n ← bytes l
  pure (ty, n)

def vec8Item : Parser ByteArray := do
  let l ← n8
  bytes l

/-- The host name of a ServerNameList (RFC 6066 §3): the first entry of type host_name (0), as
UTF-8. -/
def sniHost (names : List (Nat × ByteArray)) : Option String :=
  (names.find? (fun e => e.1 == 0)).bind fun e => String.fromUTF8? e.2

/-- The ClientHello extensions the server reads the data of: server_name (0), supported_groups
(10), signature_algorithms (13), ALPN (16), supported_versions (43), signature_algorithms_cert
(50), key_share (51). Of every other type only the type is recorded (`extTypes`). -/
def chParsedExts : List Nat := [0, 10, 13, 16, 43, 50, 51]

/-- What one ClientHello extension `(ty, d)` contributes. The data of a parsed type must be
well-formed and is consumed exactly (`Parser.run`); the data of any other type is not read. -/
def chExt (acc : ClientHello) (ty : Nat) (d : ByteArray) : Except String ClientHello :=
  if ty = 0 then
    (Parser.run (vecOf16 serverNameEntry) d).map fun names => { acc with serverName := sniHost names }
  else if ty = 10 then (Parser.run (vecOf16 n16) d).map fun gs => { acc with groups := gs }
  else if ty = 13 then (Parser.run (vecOf16 n16) d).map fun ss => { acc with sigAlgs := ss }
  else if ty = 16 then (Parser.run (vecOf16 vec8Item) d).map fun ps => { acc with alpn := ps }
  else if ty = 43 then
    (Parser.run (do let l ← n8; sub l (many n16 l)) d).map fun vs => { acc with versions := vs }
  else if ty = 50 then
    (Parser.run (vecOf16 n16) d).map fun ss => { acc with sigAlgsCert := some ss }
  else if ty = 51 then
    (Parser.run (vecOf16 keyShareEntry) d).map fun ks => { acc with shares := ks }
  else .ok acc

/-- Apply the entries of the extension block in order (`chExt`), recording every type in
`extTypes`. -/
def applyCHExts (acc : ClientHello) : List (Nat × ByteArray) → Except String ClientHello
  | [] => .ok acc
  | (ty, d) :: es =>
    match chExt acc ty d with
    | .ok a => applyCHExts { a with extTypes := a.extTypes ++ [ty] } es
    | .error e => .error e

/-- The extension block of a ClientHello (RFC 9846 §4.2.2: `Extension extensions<7..2^16-1>`;
the lower bound was 8 in RFC 8446, an error 9846 corrects): its length, at least 7, then the
entries, which must fill it exactly (`sub`), applied to `ch`. -/
def parseCHExts (ch : ClientHello) : Parser ClientHello := do
  let extLen ← n16
  if extLen < 7 then fail "ClientHello extensions shorter than 7 bytes (RFC 9846 §4.2.2)"
  let es ← sub extLen (extEntries extLen)
  match applyCHExts ch es with
  | .ok c => pure c
  | .error e => fail e

/-- Parse a ClientHello body (the handshake message without its 4-byte header). The extension
    block is split into entries (`extEntries`, which reads it to its full length: `Parser.sub`
    refuses leftovers) and applied with `applyCHExts`; `legacy_session_id` is at most 32 bytes
    (§4.1.2). -/
def parseClientHello : Parser ClientHello := do
  let legacyVersion ← n16
  let random ← bytes 32
  let sidLen ← n8
  if sidLen > 32 then fail "legacy_session_id longer than 32 bytes"
  let sid ← bytes sidLen
  let suites ← vecOf16 n16
  let compLen ← n8
  let comp ← bytes compLen
  let ch : ClientHello := { random, sessionId := sid, suites, legacyVersion, compression := comp }
  -- extensions are optional in the grammar, but TLS 1.3 needs them
  fun b i =>
    if i ≥ b.size then .ok (ch, i) else parseCHExts ch b i

/-! ## Negotiation -/

/-- What the server will do with a ClientHello. -/
inductive Choice where
  | accept (group : Nat) (peerShare : ByteArray) (scheme : Nat) (alpn : Bool)
  /-- Send a HelloRetryRequest asking for a key share for `group` (§4.1.1, §4.1.4). -/
  | retry (group : Nat)
  /-- Abort with this alert description. -/
  | alert (code : Nat)
  deriving Inhabited

def http11 : ByteArray := ofString "http/1.1"

/-- The server's cipher suite: the first of `supportedSuites` (its order of preference) that the
    client lists; suites it does not implement are ignored (§4.1.2). -/
def pickSuite (ch : ClientHello) : Option Nat := supportedSuites.find? (ch.suites.contains ·)

/-- After a HelloRetryRequest that named `suite`, the second ClientHello must lead to the same
    suite (§4.1.4: "Servers MUST ensure that they negotiate the same cipher suite when receiving
    a conformant updated ClientHello"); otherwise `illegal_parameter`. `Server.accept` calls this
    on the second ClientHello. -/
def checkRetrySuite (suite : Nat) (ch : ClientHello) : Option Nat :=
  if pickSuite ch = some suite then none else some 47

/-- The server's group among those the client lists in supported_groups: X25519, else P-256. -/
def pickGroup (ch : ClientHello) : Option Nat :=
  if ch.groups.contains GROUP_X25519 then some GROUP_X25519
  else if ch.groups.contains GROUP_SECP256R1 then some GROUP_SECP256R1 else none

/-- A usable key share the client sent: the first X25519 share of 32 bytes, else the first P-256
    share of 65 bytes. -/
def findShare (ch : ClientHello) : Option (Nat × ByteArray) :=
  match ch.shares.find? (fun (g, k) => g == GROUP_X25519 && k.size == 32) with
  | some s => some s
  | none => ch.shares.find? (fun (g, k) => g == GROUP_SECP256R1 && k.size == 65)

/-- RFC 8446 §4.1.1 server choices, for a certificate key that signs with `scheme`, in this
    order: version (`protocol_version`), cipher suite and signature scheme
    (`handshake_failure`), group overlap in supported_groups (`handshake_failure`), ALPN
    (`no_application_protocol`), then the key share: a usable one is accepted; a share for X25519
    or P-256 of the wrong size is `illegal_parameter`; no share for a group both sides support
    means a HelloRetryRequest for the server's group. -/
def negotiate (ch : ClientHello) (scheme : Nat) : Choice :=
  if !ch.versions.contains 0x0304 then .alert 70                  -- protocol_version
  else if (pickSuite ch).isNone then .alert 40                    -- handshake_failure
  else if !ch.sigAlgs.contains scheme then .alert 40
  else match pickGroup ch with
    | none => .alert 40                                          -- no supported_groups overlap
    | some g =>
      if !ch.alpn.isEmpty && !ch.alpn.contains http11 then .alert 120   -- no_application_protocol
      else
        let alpn := ch.alpn.contains http11
        match findShare ch with
        | some (g', k) => .accept g' k scheme alpn
        | none =>
          if ch.shares.any (fun (g', _) => g' == GROUP_X25519 || g' == GROUP_SECP256R1) then
            .alert 47                                            -- malformed share for our group
          else .retry g                                          -- §4.1.1: HelloRetryRequest

/-- RFC 9846 checks on a ClientHello that come before negotiation (`none` = no objection):
* §4.2.2, Appendix E.5: `legacy_version` other than 0x0303 → `protocol_version` (70) ("A server
  which receives a legacy_version value not equal to 0x0303 MUST abort the handshake with a
  "protocol_version" alert"; this includes SSL 3.0's 0x0300 and lower);
* for a ClientHello offering TLS 1.3:
  - §4.1.2: `legacy_compression_methods` must be exactly one zero byte → `illegal_parameter` (47);
  - §4.2: no extension type twice → `illegal_parameter` (47);
  - §4.2.3 / §9.2: we authenticate with a certificate, so `signature_algorithms` (13) is required →
    `missing_extension` (109); without `pre_shared_key` (41), `supported_groups` (10) is required,
    and `supported_groups` and `key_share` (51) come together → `missing_extension` (109);
  - §4.2.9: `pre_shared_key` (41) without `psk_key_exchange_modes` (45) → `missing_extension`;
  - §4.2.11: `pre_shared_key` must be the last extension → `illegal_parameter` (47);
  - §4.2.8: every key share must be for a group listed in `supported_groups` → `illegal_parameter`
    (47), so the server never answers with a share for a group the client did not list.
A ClientHello without TLS 1.3 in `supported_versions` is left to `negotiate` (`protocol_version`). -/
def checkClientHello (ch : ClientHello) : Option Nat :=
  if ch.legacyVersion ≠ 0x0303 then some 70
  else if !ch.versions.contains 0x0304 then none
  else if ch.compression.toList != [0] then some 47
  else if !decide ch.extTypes.Nodup then some 47
  else if !ch.extTypes.contains 13 then some 109
  else if !ch.extTypes.contains 41 && !ch.extTypes.contains 10 then some 109
  else if ch.extTypes.contains 10 != ch.extTypes.contains 51 then some 109
  else if ch.extTypes.contains 41 && !ch.extTypes.contains 45 then some 109
  else if ch.extTypes.contains 41 && ch.extTypes.getLast? != some 41 then some 47
  else if ch.shares.any (fun (g, _) => !ch.groups.contains g) then some 47
  else none

/-- The server's decision on a ClientHello: the checks above, then `negotiate`.
    `Server.accept` calls exactly this. -/
def serverChoice (ch : ClientHello) (scheme : Nat) : Choice :=
  match checkClientHello ch with
  | some a => .alert a
  | none => negotiate ch scheme

/-- The server's decision on the second ClientHello, after a HelloRetryRequest for `group`
    (`Server.accept` calls exactly this): the checks of `checkClientHello`; no `early_data`
    (§4.1.2: "Early data is not permitted after a HelloRetryRequest") → `illegal_parameter`;
    exactly one key share, for `group` (§4.1.2, §4.2.8) → otherwise `illegal_parameter`; then
    `negotiate`, which must accept that share (anything but an alert is `illegal_parameter`). -/
def serverChoice2 (ch : ClientHello) (group scheme : Nat) : Choice :=
  match checkClientHello ch with
  | some a => .alert a
  | none =>
    if ch.extTypes.contains 42 then .alert 47
    else if ch.shares.map (·.1) != [group] then .alert 47
    else match negotiate ch scheme with
      | .accept g k sc alpn => if g == group then .accept g k sc alpn else .alert 47
      | .retry _ => .alert 47
      | .alert a => .alert a

/-- §4.1.2: the second ClientHello (after a HelloRetryRequest) must be the first one with only
the key share (and early data, cookie, pre_shared_key, padding) changed. The server checks the
fields its choice of certificate depended on: server_name, signature_algorithms and
signature_algorithms_cert; a change is `illegal_parameter` (47). `Server.accept` calls this on
the second ClientHello. -/
def checkSecondHello (ch1 ch2 : ClientHello) : Option Nat :=
  if ch2.serverName = ch1.serverName ∧ ch2.sigAlgs = ch1.sigAlgs ∧
      ch2.sigAlgsCert = ch1.sigAlgsCert then none
  else some 47

/-! ## Server messages -/

def vec24 (b : ByteArray) : ByteArray := be24 b.size ++ b

/-- ServerHello body: TLS 1.3, the cipher suite `suite`, the server key share; echoes the session
    id. -/
def serverHelloBody (random sid : ByteArray) (group : Nat) (pub : ByteArray) (suite : Nat) :
    ByteArray :=
  be16 0x0303 ++ random ++ vec8 sid ++ be16 suite ++ u8 0 ++
    vec16 (ext 43 (be16 0x0304) ++ ext 51 (be16 group ++ vec16 pub))

def serverHello (random sid : ByteArray) (group : Nat) (pub : ByteArray) (suite : Nat) :
    ByteArray :=
  Record.hsMsg 2 (serverHelloBody random sid group pub suite)

/-- HelloRetryRequest body (§4.1.4): a ServerHello with `random = hrrRandom`, the echoed session
    id, the cipher suite `suite`, and exactly supported_versions = 0x0304 and key_share = the
    selected group. -/
def helloRetryRequestBody (sid : ByteArray) (group : Nat) (suite : Nat) : ByteArray :=
  be16 0x0303 ++ hrrRandom ++ vec8 sid ++ be16 suite ++ u8 0 ++
    vec16 (ext 43 (be16 0x0304) ++ ext 51 (be16 group))

def helloRetryRequest (sid : ByteArray) (group : Nat) (suite : Nat) : ByteArray :=
  Record.hsMsg 2 (helloRetryRequestBody sid group suite)

def encryptedExtensions (alpn : Bool) : ByteArray :=
  Record.hsMsg 8 (vec16 (if alpn then ext 16 (vec16 (vec8 http11)) else ByteArray.empty))

def certificateMsg (chain : List ByteArray) : ByteArray :=
  Record.hsMsg 11 (u8 0 ++ vec24 (concatAll (chain.map fun c => vec24 c ++ be16 0)))

def certVerifyMsg (scheme : Nat) (sig : ByteArray) : ByteArray :=
  Record.hsMsg 15 (be16 scheme ++ vec16 sig)

def finishedMsg (baseKey transcript : ByteArray) : ByteArray :=
  Record.hsMsg 20 (finishedVerify baseKey transcript)

/-- The server's flight after ServerHello, as one byte string of handshake messages, and the
transcript through the server Finished. `transcript` is `ClientHello ‖ ServerHello`. -/
def serverFlight (secrets : HsSecrets) (transcript : ByteArray) (chain : List ByteArray)
    (key : Sign.PrivKey) (alpn : Bool) (salt : ByteArray) : Option (ByteArray × ByteArray) := do
  let t := transcript ++ encryptedExtensions alpn ++ certificateMsg chain
  let (scheme, sig) ← Sign.certVerify key (SHA256.hash t) salt
  -- §4.4.3: sign only with the scheme `serverChoice` checked against the client's
  -- signature_algorithms (`key.scheme`); a defensive check, kept in this module so the
  -- requirement does not depend on how `Sign.certVerify` is written.
  if scheme ≠ key.scheme then none else
  let t := t ++ certVerifyMsg scheme sig
  let fin := finishedMsg secrets.serverHs t
  let flight := encryptedExtensions alpn ++ certificateMsg chain ++ certVerifyMsg scheme sig ++ fin
  pure (flight, t ++ fin)

/-! ## Facts about the negotiation helpers -/

theorem findShare_some (ch : ClientHello) (g : Nat) (k : ByteArray)
    (h : findShare ch = some (g, k)) :
    (g, k) ∈ ch.shares ∧ ((g = GROUP_X25519 ∧ k.size = 32) ∨ (g = GROUP_SECP256R1 ∧ k.size = 65)) := by
  unfold findShare at h
  split at h
  · rename_i s hf
    cases h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨hm, Or.inl hp⟩
  · have hm := List.mem_of_find?_eq_some h
    have hp := List.find?_some h
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨hm, Or.inr hp⟩

/-- The server's suite is one the client offered: ChaCha20-Poly1305 whenever offered, otherwise
    AES-128-GCM. -/
theorem pickSuite_some (ch : ClientHello) (s : Nat) (h : pickSuite ch = some s) :
    s ∈ ch.suites ∧
      (s = TLS_CHACHA20_POLY1305_SHA256 ∨
        (s = TLS_AES_128_GCM_SHA256 ∧ TLS_CHACHA20_POLY1305_SHA256 ∉ ch.suites)) := by
  unfold pickSuite supportedSuites at h
  by_cases h1 : TLS_CHACHA20_POLY1305_SHA256 ∈ ch.suites
  · simp [List.find?, h1] at h
    subst h
    exact ⟨h1, Or.inl rfl⟩
  · by_cases h2 : TLS_AES_128_GCM_SHA256 ∈ ch.suites
    · simp [List.find?, h1, h2] at h
      subst h
      exact ⟨h2, Or.inr ⟨rfl, h1⟩⟩
    · simp [List.find?, h1, h2] at h

theorem pickSuite_isSome (ch : ClientHello) (h : ¬ (pickSuite ch).isNone = true) :
    ∃ s, pickSuite ch = some s := by
  cases hp : pickSuite ch with
  | none => rw [hp] at h; exact absurd rfl h
  | some s => exact ⟨s, rfl⟩

/-- `pickSuite` is `none` exactly when the client offers no suite the server implements. -/
theorem pickSuite_none (ch : ClientHello) :
    pickSuite ch = none ↔ ∀ s ∈ supportedSuites, s ∉ ch.suites := by
  unfold pickSuite
  rw [List.find?_eq_none]
  simp

theorem pickGroup_some (ch : ClientHello) (g : Nat) (h : pickGroup ch = some g) :
    g ∈ ch.groups ∧ (g = GROUP_X25519 ∨ g = GROUP_SECP256R1) := by
  unfold pickGroup at h
  split at h
  · rename_i h1; cases h; exact ⟨by simpa using h1, Or.inl rfl⟩
  · split at h
    · rename_i _ h2; cases h; exact ⟨by simpa using h2, Or.inr rfl⟩
    · cases h

theorem pickGroup_none (ch : ClientHello) :
    pickGroup ch = none ↔ GROUP_X25519 ∉ ch.groups ∧ GROUP_SECP256R1 ∉ ch.groups := by
  unfold pickGroup
  by_cases h1 : GROUP_X25519 ∈ ch.groups <;> by_cases h2 : GROUP_SECP256R1 ∈ ch.groups <;>
    simp [h1, h2]

theorem chExt_other (acc : ClientHello) (ty : Nat) (d : ByteArray) (h : ty ∉ chParsedExts) :
    chExt acc ty d = .ok acc := by
  simp only [chParsedExts, List.mem_cons, not_or] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, -⟩ := h
  simp [chExt, h0, h1, h2, h3, h4, h5, h6]

/-- **The ClientHello the server works with does not depend on the contents of any extension it
does not parse** (`chParsedExts`): unrecognized extensions, status_request_v2, padding, ... are
skipped, only their type is recorded (RFC 8446 §4.1.2 "Servers MUST ignore unrecognized
extensions", §4.4.2.1, §9.3). -/
theorem applyCHExts_congr : ∀ (acc : ClientHello) (es es' : List (Nat × ByteArray)),
    SameExcept (· ∈ chParsedExts) es es' → applyCHExts acc es = applyCHExts acc es'
  | _, [], [], _ => rfl
  | acc, (t, d) :: es, (t', d') :: es', ⟨h1, h2, h3⟩ => by
    simp only at h1 h2
    subst h1
    by_cases hk : t ∈ chParsedExts
    · rw [h2 hk]
      simp only [applyCHExts]
      cases chExt acc t d' with
      | ok a => exact applyCHExts_congr _ es es' h3
      | error e => rfl
    · simp only [applyCHExts, chExt_other acc t d hk, chExt_other acc t d' hk]
      exact applyCHExts_congr _ es es' h3
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

theorem alpn_ok_of (ch : ClientHello) (h : ¬ (!ch.alpn.isEmpty && !ch.alpn.contains http11) = true) :
    ch.alpn = [] ∨ http11 ∈ ch.alpn := by
  by_cases hm : http11 ∈ ch.alpn
  · exact Or.inr hm
  · left
    cases hc : ch.alpn with
    | nil => rfl
    | cons x xs =>
      exfalso
      apply h
      rw [hc] at hm ⊢
      simp [hm]

end LeanTLS.TLS13
