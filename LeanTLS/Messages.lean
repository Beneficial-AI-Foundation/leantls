import LeanTLS.Record
import LeanTLS.SHA256
import LeanTLS.IP
/-!
# TLS 1.3 handshake messages: ClientHello builder, ServerHello / Certificate parsers

The parsers are total cursor parsers. `Parser.run` and `Parser.sub` require their input to be
consumed exactly (RFC 8446 §6: trailing bytes are a `decode_error`), and the extension and
certificate loops get as much fuel as their input has bytes, so no element is silently dropped.
-/
namespace LeanTLS.TLS13
open LeanTLS.Record

def TLS_CHACHA20_POLY1305_SHA256 : Nat := 0x1303
def TLS_AES_128_GCM_SHA256 : Nat := 0x1301

/-- The cipher suites LeanTLS implements, in its default order of preference (RFC 8446 §9.1:
    TLS_AES_128_GCM_SHA256 is the MUST; ChaCha20-Poly1305 is preferred because its pure-Lean
    implementation is faster). The client offers them in this order unless configured otherwise
    (`offeredSuites`); the server picks the first of them the client offers (`pickSuite`). -/
def supportedSuites : List Nat := [TLS_CHACHA20_POLY1305_SHA256, TLS_AES_128_GCM_SHA256]

/-- The suites a client configured with `cfg` offers: the supported ones among `cfg`, in `cfg`'s
    order and without repeats; all supported suites when that leaves none. -/
def offeredSuites (cfg : List Nat) : List Nat :=
  let s := (cfg.filter (supportedSuites.contains ·)).eraseDups
  if s.isEmpty then supportedSuites else s

theorem offeredSuites_supported (cfg : List Nat) (s : Nat) (h : s ∈ offeredSuites cfg) :
    s = 0x1303 ∨ s = 0x1301 := by
  unfold offeredSuites at h
  simp only at h
  split at h
  · simp only [supportedSuites, TLS_CHACHA20_POLY1305_SHA256, TLS_AES_128_GCM_SHA256,
      List.mem_cons, List.not_mem_nil, or_false] at h
    exact h
  · rw [List.mem_eraseDups, List.mem_filter] at h
    have h2 := h.2
    simp only [supportedSuites, TLS_CHACHA20_POLY1305_SHA256, TLS_AES_128_GCM_SHA256,
      List.contains_eq_mem, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at h2
    exact h2

/-- AEAD key length of a suite (RFC 8446 Appendix B.4, RFC 5116): 16 bytes for
    TLS_AES_128_GCM_SHA256, 32 bytes for TLS_CHACHA20_POLY1305_SHA256. The record layer's AEAD
    is AES-128-GCM exactly for 16-byte keys (`AEAD.sealMsg_gcm`). -/
def suiteKeyLen (suite : Nat) : Nat := if suite = TLS_AES_128_GCM_SHA256 then 16 else 32

def suiteName (suite : Nat) : String :=
  if suite = TLS_AES_128_GCM_SHA256 then "AES-128-GCM" else "ChaCha20-Poly1305"
def GROUP_X25519 : Nat := 0x001d
def GROUP_SECP256R1 : Nat := 0x0017

/-- A total cursor parser over a fixed byte string. -/
abbrev Parser (α : Type) := ByteArray → Nat → Except String (α × Nat)

namespace Parser
def pure' (a : α) : Parser α := fun _ i => .ok (a, i)
def bind' (p : Parser α) (f : α → Parser β) : Parser β := fun b i =>
  match p b i with
  | .ok (a, j) => f a b j
  | .error e => .error e
instance : Monad Parser where
  pure := pure'
  bind := bind'
def fail (msg : String) : Parser α := fun _ _ => .error msg
def bytes (n : Nat) : Parser ByteArray := fun b i =>
  if i + n ≤ b.size then .ok (b.extract i (i + n), i + n) else .error "truncated"
def n8 : Parser Nat := fun b i => if i + 1 ≤ b.size then .ok (rd8 b i, i + 1) else .error "truncated"
def n16 : Parser Nat := fun b i => if i + 2 ≤ b.size then .ok (rd16 b i, i + 2) else .error "truncated"
def n24 : Parser Nat := fun b i => if i + 3 ≤ b.size then .ok (rd24 b i, i + 3) else .error "truncated"
/-- The rest of the (sub-)buffer, skipped. -/
def rest : Parser ByteArray := fun b i => .ok (b.extract i b.size, max i b.size)
/-- Run `p` on the whole buffer; it must consume all of it (trailing bytes are an error). -/
def run (p : Parser α) (b : ByteArray) : Except String α :=
  match p b 0 with
  | .ok (a, j) => if j = b.size then .ok a else .error "trailing bytes"
  | .error e => .error e
/-- Run `p` on the next `n` bytes as a sub-buffer; it must consume all of them. -/
def sub (n : Nat) (p : Parser α) : Parser α := do
  let s ← bytes n
  match p s 0 with
  | .ok (a, j) => if j = s.size then pure a else fail "trailing bytes"
  | .error e => fail e

/-! Reading a successful parse backwards (used for the field theorems below). -/

theorem bind_ok {α β : Type} {p : Parser α} {f : α → Parser β} {b : ByteArray} {i : Nat} {x : β}
    {k : Nat} (h : (p >>= f) b i = .ok (x, k)) : ∃ a j, p b i = .ok (a, j) ∧ f a b j = .ok (x, k) := by
  change bind' p f b i = _ at h
  unfold bind' at h
  split at h
  · rename_i a j hp; exact ⟨a, j, hp, h⟩
  · cases h

theorem pure_ok {α : Type} {a x : α} {b : ByteArray} {i k : Nat}
    (h : (pure a : Parser α) b i = .ok (x, k)) : x = a ∧ k = i := by
  change Except.ok (a, i) = _ at h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem bytes_ok {n : Nat} {b : ByteArray} {i : Nat} {s : ByteArray} {j : Nat}
    (h : bytes n b i = .ok (s, j)) : s = b.extract i (i + n) ∧ j = i + n := by
  unfold bytes at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
  · cases h

theorem n8_ok {b : ByteArray} {i v j : Nat} (h : n8 b i = .ok (v, j)) : v = rd8 b i ∧ j = i + 1 := by
  unfold n8 at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
  · cases h

theorem n16_ok {b : ByteArray} {i v j : Nat} (h : n16 b i = .ok (v, j)) : v = rd16 b i ∧ j = i + 2 := by
  unfold n16 at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
  · cases h

theorem run_ok {α : Type} {p : Parser α} {b : ByteArray} {a : α} (h : run p b = .ok a) :
    p b 0 = .ok (a, b.size) := by
  unfold run at h
  split at h
  · rename_i a' j hp
    split at h
    · rename_i hj; cases h; rw [hp, hj]
    · cases h
  · cases h
end Parser

open Parser

/-! ## ClientHello -/

def ext (ty : Nat) (data : ByteArray) : ByteArray := be16 ty ++ be16 data.size ++ data

def vec8 (b : ByteArray) : ByteArray := u8 b.size ++ b
def vec16 (b : ByteArray) : ByteArray := be16 b.size ++ b

/-- Signature schemes we can verify (CertificateVerify: ECDSA / RSA-PSS; certificates also
    use PKCS#1 v1.5). -/
def sigAlgs : List Nat :=
  [0x0403, 0x0503, 0x0804, 0x0805, 0x0806, 0x0401, 0x0501, 0x0601]

/-- Signature schemes we accept in certificates, sent as signature_algorithms_cert (RFC 8446
    §4.2.3): ECDSA P-256/SHA-256 and P-384/SHA-384, RSASSA-PSS with an rsaEncryption key and
    SHA-256/384/512, RSASSA-PKCS1-v1_5 with SHA-256/384/512 (lowest priority). Every one of them
    is verified by `X509.verifyWith`. -/
def sigAlgsCert : List Nat :=
  [0x0403, 0x0503, 0x0804, 0x0805, 0x0806, 0x0401, 0x0501, 0x0601]

def concatAll (l : List ByteArray) : ByteArray := l.foldl (· ++ ·) ByteArray.empty

/-- The server_name extension for `host`, or nothing when `host` is an IP address literal
    (RFC 6066 §3: "Literal IPv4 and IPv6 addresses are not permitted in HostName"). -/
def serverNameExt (host : String) : ByteArray :=
  if IP.isIPLiteral host then ByteArray.empty else ext 0 (vec16 (u8 0 ++ vec16 (ofString host)))

/-- **No SNI for IP literals.** -/
theorem serverNameExt_ip (host : String) (h : IP.isIPLiteral host = true) :
    serverNameExt host = ByteArray.empty := by
  simp [serverNameExt, h]

theorem serverNameExt_name (host : String) (h : IP.isIPLiteral host = false) :
    serverNameExt host = ext 0 (vec16 (u8 0 ++ vec16 (ofString host))) := by
  simp [serverNameExt, h]

/-- ClientHello body offering TLS 1.3, the cipher suites `suites` (by default
    TLS_CHACHA20_POLY1305_SHA256 then TLS_AES_128_GCM_SHA256), groups X25519 and P-256,
    signature_algorithms and signature_algorithms_cert, with one key share `(group, public key)`;
    `cookie` echoes a HelloRetryRequest cookie.
    server_name is sent only for a DNS name (`serverNameExt`). -/
def clientHelloBody (random sessionId : ByteArray) (share : Nat × ByteArray) (host : String)
    (cookie : Option ByteArray := none) (suites : List Nat := supportedSuites) : ByteArray :=
  let exts := concatAll [
    serverNameExt host,                                    -- server_name (not for IP literals)
    ext 10 (vec16 (be16 GROUP_X25519 ++ be16 GROUP_SECP256R1)), -- supported_groups
    ext 13 (vec16 (concatAll (sigAlgs.map be16))),         -- signature_algorithms
    ext 50 (vec16 (concatAll (sigAlgsCert.map be16))),     -- signature_algorithms_cert
    ext 16 (vec16 (vec8 (ofString "http/1.1"))),           -- ALPN
    ext 43 (vec8 (be16 0x0304)),                           -- supported_versions
    ext 45 (vec8 (u8 1)),                                  -- psk_key_exchange_modes: psk_dhe_ke
    ext 51 (vec16 (be16 share.1 ++ vec16 share.2))] ++    -- key_share
    (match cookie with | some c => ext 44 c | none => ByteArray.empty)   -- cookie
  be16 0x0303 ++ random ++ vec8 sessionId ++ vec16 (concatAll (suites.map be16)) ++
    vec8 (u8 0) ++ vec16 exts

def clientHello (random sessionId : ByteArray) (share : Nat × ByteArray) (host : String)
    (cookie : Option ByteArray := none) (suites : List Nat := supportedSuites) : ByteArray :=
  hsMsg 1 (clientHelloBody random sessionId share host cookie suites)

/-- The ClientHello is a well-framed handshake message of type 1. -/
theorem parseHs_clientHello (r s : ByteArray) (k : Nat × ByteArray) (host : String)
    (c : Option ByteArray) (su : List Nat) (rest : ByteArray)
    (h : (clientHelloBody r s k host c su).size < 16777216) :
    parseHs (clientHello r s k host c su ++ rest) = some (1, clientHelloBody r s k host c su, rest) :=
  parseHs_hsMsg 1 (by decide) _ rest h

/-! ## ServerHello -/

/-- SHA-256("HelloRetryRequest"): the `random` value marking a HelloRetryRequest. -/
def hrrRandom : ByteArray :=
  ofHex "cf21ad74e59a6111be1d8c021e65b891c2a211167abb8c5e079e09e2c8a8339c"

structure ServerHello where
  cipherSuite : Nat
  version : Nat
  keyShareGroup : Nat
  keyShare : ByteArray
  /-- Raw `cookie` extension data from a HelloRetryRequest (to be echoed). -/
  cookie : Option ByteArray := none
  /-- `ServerHello.legacy_version`. -/
  legacyVersion : Nat := 0x0303
  /-- `ServerHello.random` (32 bytes). -/
  random : ByteArray := ByteArray.empty
  /-- `legacy_session_id_echo`. -/
  sessionIdEcho : ByteArray := ByteArray.empty
  /-- `legacy_compression_method`. -/
  compression : Nat := 0
  /-- Extension types in the order received (duplicates kept). -/
  extTypes : List Nat := []

/-- A HelloRetryRequest is a ServerHello whose `random` is exactly `hrrRandom` (§4.1.3): all
    32 bytes are compared. -/
def ServerHello.isHRR (sh : ServerHello) : Bool := sh.random == hrrRandom

theorem ServerHello.isHRR_iff (sh : ServerHello) : sh.isHRR = true ↔ sh.random = hrrRandom := by
  simp [ServerHello.isHRR]

/-- ServerHello / HelloRetryRequest extensions; `hrr` selects the key_share format
    (HelloRetryRequest: only `selected_group`). -/
def parseExts (hrr : Bool) (acc : ServerHello) : Nat → Parser ServerHello
  | 0 => pure acc
  | fuel + 1 => fun b i =>
    if i ≥ b.size then .ok (acc, i) else
    (do
      let ty ← n16
      let len ← n16
      let acc ← sub len (match ty with
        | 43 => do let v ← n16; pure { acc with version := v }
        | 44 => do let c ← bytes len; pure { acc with cookie := some c }
        | 51 => do
          let g ← n16
          if hrr then pure { acc with keyShareGroup := g } else
          let kl ← n16; let k ← bytes kl
          pure { acc with keyShareGroup := g, keyShare := k }
        | _ => do let _ ← rest; pure acc)
      parseExts hrr { acc with extTypes := acc.extTypes ++ [ty] } fuel) b i

/-- Everything after `random`. `legacy_session_id_echo` is at most 32 bytes (§4.1.3). -/
def parseServerHelloRest (isHRR : Bool) : Parser ServerHello := do
  let sidLen ← n8
  if sidLen > 32 then fail "legacy_session_id_echo longer than 32 bytes"
  let sid ← bytes sidLen
  let suite ← n16
  let comp ← n8
  let extLen ← n16
  sub extLen (parseExts isHRR
    { cipherSuite := suite, version := 0x0303, keyShareGroup := 0, keyShare := ByteArray.empty,
      sessionIdEcho := sid, compression := comp } extLen)

def parseServerHello : Parser ServerHello := do
  let legacyVersion ← n16
  let random ← bytes 32
  let sh ← parseServerHelloRest (random == hrrRandom)
  pure { sh with legacyVersion, random }

/-- **The parsed `random` is bytes 2–33 of the message, and the message is a HelloRetryRequest
    exactly when they are `hrrRandom`.** -/
theorem parseServerHello_isHRR (b : ByteArray) (sh : ServerHello)
    (h : Parser.run parseServerHello b = .ok sh) :
    sh.random = b.extract 2 34 ∧ (sh.isHRR = true ↔ sh.random = hrrRandom) := by
  refine ⟨?_, ServerHello.isHRR_iff sh⟩
  have h := Parser.run_ok h
  unfold parseServerHello at h
  obtain ⟨lv, j1, h1, h⟩ := Parser.bind_ok h
  obtain ⟨-, rfl⟩ := Parser.n16_ok h1
  obtain ⟨rnd, j2, h2, h⟩ := Parser.bind_ok h
  obtain ⟨rfl, rfl⟩ := Parser.bytes_ok h2
  obtain ⟨sh0, j3, -, h⟩ := Parser.bind_ok h
  obtain ⟨rfl, -⟩ := Parser.pure_ok h
  rfl

/-- Extension types of an extension block (the block without its length prefix), in order. -/
def parseExtTypes : Nat → Parser (List Nat)
  | 0 => pure []
  | fuel + 1 => fun b i =>
    if i ≥ b.size then .ok ([], i) else
    (do
      let ty ← n16
      let len ← n16
      let _ ← bytes len
      let rest ← parseExtTypes fuel
      pure (ty :: rest)) b i

/-- EncryptedExtensions body (RFC 8446 §4.3.1): the extension types it carries. -/
def parseEncryptedExtensions : Parser (List Nat) := do
  let l ← n16
  sub l (parseExtTypes l)

/-- The transcript prefix replacing ClientHello1 after a HelloRetryRequest (RFC 8446 §4.4.1). -/
def messageHash (ch1 : ByteArray) : ByteArray := hsMsg 254 (SHA256.hash ch1)

/-- CertificateVerify body: `scheme(2) ‖ vec16 signature`. -/
def parseCertVerify : Parser (Nat × ByteArray) := do
  let scheme ← n16
  let l ← n16
  let sig ← bytes l
  pure (scheme, sig)

/-! ## Certificate (chain extraction; validation is in `LeanTLS.X509`) -/

/-- `CertificateEntry`s: `(DER certificate, raw extensions block)`. -/
def parseCertEntries : Nat → Parser (List (ByteArray × ByteArray))
  | 0 => pure []
  | fuel + 1 => fun b i =>
    if i ≥ b.size then .ok ([], i) else
    (do
      let cl ← n24; let c ← bytes cl
      let el ← n16; let e ← bytes el
      let rest ← parseCertEntries fuel
      pure ((c, e) :: rest)) b i

/-- `certificate_list` (with its 3-byte length), every entry parsed. -/
def parseCertList : Parser (List (ByteArray × ByteArray)) := do
  let listLen ← n24
  sub listLen (parseCertEntries listLen)

def parseCertificate : Parser (List ByteArray) := do
  let ctxLen ← n8
  let _ ← bytes ctxLen
  let es ← parseCertList
  pure (es.map (·.1))

/-- Certificate body: `(certificate_request_context, entries)`, each entry
    `(DER certificate, extensions block)`. -/
def parseCertificateCtx : Parser (ByteArray × List (ByteArray × ByteArray)) := do
  let ctxLen ← n8
  let ctx ← bytes ctxLen
  let es ← parseCertList
  pure (ctx, es)

/-- **The context returned is the one on the wire**: byte 0 is its length, and it is the bytes
    after it. -/
theorem parseCertificateCtx_ctx (b ctx : ByteArray) (es : List (ByteArray × ByteArray))
    (h : Parser.run parseCertificateCtx b = .ok (ctx, es)) :
    ctx = b.extract 1 (1 + rd8 b 0) := by
  have h := Parser.run_ok h
  unfold parseCertificateCtx at h
  obtain ⟨l, j1, h1, h⟩ := Parser.bind_ok h
  obtain ⟨rfl, rfl⟩ := Parser.n8_ok h1
  obtain ⟨c, j2, h2, h⟩ := Parser.bind_ok h
  obtain ⟨rfl, rfl⟩ := Parser.bytes_ok h2
  obtain ⟨es', j3, -, h⟩ := Parser.bind_ok h
  obtain ⟨he, -⟩ := Parser.pure_ok h
  simp only [Prod.mk.injEq] at he
  rw [he.1, Nat.zero_add, Nat.add_comm]

end LeanTLS.TLS13
