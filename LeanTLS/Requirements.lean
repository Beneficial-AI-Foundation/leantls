import LeanTLS.Client
import LeanTLS.Server
/-!
# RFC 8446 requirements as theorems

Each `T<n>` below quotes one or more MUST-level sentences of RFC 8446 (TLS 1.3) and proves, for
all inputs, a statement about the functions the client (`LeanTLS.connect`, `Conn.*`) and the
server (`Server.accept`, `Server.Conn.*`) actually call. Where the decision sits inside IO code,
it was extracted into a pure function in the same module (`Client.lean`, `Server.lean`,
`ServerMessages.lean`), the IO code calls it, and the docstring says where.

What this is and is not:
* It is our reading of the RFC sentences, stated in Lean and proved. It is not a proof against an
  independent formalisation of TLS 1.3, and it says nothing about the cryptographic strength of
  the primitives.
* The IO loops themselves (sockets, refs, `while`) are not verified; the theorems cover the pure
  decisions they call. "Called by" notes were checked by reading the code.
* `docs/rfc8446-musts.csv` maps every MUST/SHALL/REQUIRED sentence of the RFC to a requirement
  here, or says why it is not applicable, or that it is implemented but not proved, or missing.

All proofs are kernel-checked; no `native_decide`, no `sorry`, no new axioms.
-/
namespace LeanTLS.Requirements
open LeanTLS TLS13 Record

/-! ## Record layer (RFC 8446 §5) -/

/-- **T1 — per-record nonce (§5.3).**
"The 64-bit record sequence number is encoded in network byte order and padded to the left with
zeros to iv_length. The padded sequence number is XORed with either the static client_write_iv or
server_write_iv (depending on the role)."

Proved: for every sequence number below 2^64, `Record.nonce` (used by `sealRecord` and
`openChecked`, i.e. for every protected record either side sends or receives) is
`iv XOR (0x00000000 ‖ be64(seq))`; and with a 12-byte IV (every IV the key schedule derives, see
`T2_ofSecret`) distinct sequence numbers give distinct nonces. -/
theorem T1_nonce (iv : ByteArray) (s t : Nat) (hs : s < 2 ^ 64) (ht : t < 2 ^ 64) :
    nonce iv s = xorWith iv (zeros 4 ++ beN 8 s) ∧
    (iv.size = 12 → nonce iv s = nonce iv t → s = t) :=
  ⟨nonce_eq_rfc iv s hs, fun hiv h => nonce_injective iv hiv s t hs ht h⟩

/-- **T2a — sequence numbers start at zero (§5.3).**
"Each sequence number is set to zero at the beginning of a connection and whenever the key is
changed; the first record transmitted under a particular traffic key MUST use sequence number 0."

Proved: a direction made from a traffic secret (`Dir.ofSecret`, used for the handshake keys, the
application keys and after every KeyUpdate, in `connect`, `Server.accept` and both
`handlePostHandshake`s) has sequence number 0 and a 12-byte IV. -/
theorem T2_ofSecret (sec : ByteArray) :
    (Dir.ofSecret sec).seq = 0 ∧ (Dir.ofSecret sec).keys.iv.size = 12 := by
  refine ⟨rfl, ?_⟩
  simp [Dir.ofSecret, trafficKeys]

/-- **T2b — one sequence number per record, no wrap (§5.3).**
"If a TLS implementation would need to wrap a sequence number, it MUST either rekey (Section
4.6.3) or terminate the connection."

Proved: `Dir.seal` (every record the client sends via `Conn.sendRecord`, every record the server
sends after the handshake via `Dir.sealAll`) protects with the current sequence number, which is
below 2^64, and the next direction has the same keys and sequence number + 1; it refuses
(`none`, the callers then fail the connection) exactly when the sequence number has reached 2^64. -/
theorem T2_seal (d : Dir) (ty : UInt8) (c r : ByteArray) (d' : Dir)
    (h : d.seal ty c = some (r, d')) :
    d.seq < 2 ^ 64 ∧ r = sealRecord d.keys.key d.keys.iv d.seq ty c ∧
    d'.seq = d.seq + 1 ∧ d'.keys = d.keys ∧ d'.secret = d.secret := by
  unfold Dir.seal at h
  split at h
  · rename_i hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hlt, rfl, rfl, rfl, rfl⟩
  · cases h

theorem T2_seal_none (d : Dir) (ty : UInt8) (c : ByteArray) :
    d.seal ty c = none ↔ 2 ^ 64 ≤ d.seq := by
  unfold Dir.seal seqLimit
  split <;> simp_all

/-- **T2c — receiving side (§5.3).** `Dir.open` (every protected record either side receives)
decrypts with the current sequence number (below 2^64) through `Record.openChecked`, and
advances it by exactly one; the keys do not change. -/
theorem T2_open (d : Dir) (hdr body : ByteArray) (r : ByteArray × UInt8) (d' : Dir)
    (h : d.open hdr body = .ok (r, d')) :
    d.seq < 2 ^ 64 ∧ openChecked d.keys.key d.keys.iv d.seq hdr body = .ok r ∧
    d'.seq = d.seq + 1 ∧ d'.keys = d.keys ∧ d'.secret = d.secret := by
  unfold Dir.open at h
  split at h
  · rename_i hlt
    split at h
    · rename_i r' hr
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hlt, hr, rfl, rfl, rfl⟩
    · cases h
  · cases h

/-- `Dir.seal` applied to a list of records in turn (what `Conn.write`'s loop and `Dir.sealAll`
do, one record at a time). -/
def sealRun (d : Dir) : List (UInt8 × ByteArray) → Option (List ByteArray × Dir)
  | [] => some ([], d)
  | (ty, c) :: ms =>
    match d.seal ty c with
    | none => none
    | some (r, d') =>
      match sealRun d' ms with
      | none => none
      | some (rs, d'') => some (r :: rs, d'')

theorem sealRun_spec : ∀ (ms : List (UInt8 × ByteArray)) (d : Dir) (rs : List ByteArray) (d' : Dir),
    sealRun d ms = some (rs, d') →
    rs.length = ms.length ∧ d'.seq = d.seq + ms.length ∧ d'.keys = d.keys ∧
    ∀ i (hi : i < ms.length), d.seq + i < 2 ^ 64 ∧
      rs[i]? = some (sealRecord d.keys.key d.keys.iv (d.seq + i) ms[i].1 ms[i].2)
  | [], d, rs, d', h => by
    simp only [sealRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨rfl, rfl, rfl, fun i hi => absurd hi (by simp)⟩
  | (ty, c) :: ms, d, rs, d', h => by
    simp only [sealRun] at h
    split at h
    · cases h
    · rename_i r d1 h1
      split at h
      · cases h
      · rename_i rs1 d2 h2
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hlt, hr, hseq, hkeys, _⟩ := T2_seal d ty c r d1 h1
        obtain ⟨ihl, ihs, ihk, ihi⟩ := sealRun_spec ms d1 rs1 d2 h2
        refine ⟨by simp [ihl], by simp [ihs, hseq]; omega, by rw [ihk, hkeys], ?_⟩
        intro i hi
        cases i with
        | zero => exact ⟨by omega, by simp [hr]⟩
        | succ j =>
          have hj : j < ms.length := by simp at hi; omega
          obtain ⟨a, b⟩ := ihi j hj
          refine ⟨by rw [hseq] at a; omega, ?_⟩
          simp only [List.getElem?_cons_succ, List.getElem_cons_succ, b, hkeys, hseq]
          congr 2; omega

/-- **T2d — no nonce reuse within a direction (§5.3, combining T1 and T2).**
Proved: when a direction made by `Dir.ofSecret` protects a sequence of records with `Dir.seal`,
record `i` uses sequence number `i` (all below 2^64), and any two different records of the
sequence use different nonces under the same key. -/
theorem T2_no_nonce_reuse (sec : ByteArray) (ms : List (UInt8 × ByteArray)) (rs : List ByteArray)
    (d' : Dir) (h : sealRun (Dir.ofSecret sec) ms = some (rs, d')) (i j : Nat)
    (hi : i < ms.length) (hj : j < ms.length) (hij : i ≠ j) :
    rs[i]? = some (sealRecord (Dir.ofSecret sec).keys.key (Dir.ofSecret sec).keys.iv i ms[i].1 ms[i].2) ∧
    nonce (Dir.ofSecret sec).keys.iv i ≠ nonce (Dir.ofSecret sec).keys.iv j := by
  obtain ⟨_, _, _, hall⟩ := sealRun_spec ms _ rs d' h
  obtain ⟨hi1, hi2⟩ := hall i hi
  obtain ⟨hj1, _⟩ := hall j hj
  have h0 := (T2_ofSecret sec)
  rw [h0.1, Nat.zero_add] at hi1 hi2 hj1
  exact ⟨hi2, fun e => hij (nonce_injective _ h0.2 i j hi1 hj1 e)⟩

/-- **T3 — record length limits (§5.1, §5.2).**
"The length MUST NOT exceed 2^14 bytes. An endpoint that receives a record that exceeds this
length MUST terminate the connection with a "record_overflow" alert." (TLSPlaintext)
"An endpoint that receives a record from its peer with TLSCiphertext.length larger than
2^14 + 256 octets MUST terminate the connection with a "record_overflow" alert."

Proved: `checkRecordLen` (called on every received record header by `LeanTLS.readRecord` and
`Server.readRecord`, which then fail the connection) accepts exactly the lengths up to 2^14 + 256
for protected records (outer type 23) and up to 2^14 for all other records, and otherwise answers
`record_overflow` (22). -/
theorem T3_record_length (ty len : Nat) :
    (checkRecordLen ty len = none ↔ len ≤ maxRecordLen ty) ∧
    (checkRecordLen ty len = none ∨ checkRecordLen ty len = some 22) ∧
    maxRecordLen 23 = 2 ^ 14 + 256 ∧ (ty ≠ 23 → maxRecordLen ty = 2 ^ 14) := by
  refine ⟨checkRecordLen_none ty len, ?_, rfl, fun h => by simp [maxRecordLen, h, maxPlaintextLen]⟩
  unfold checkRecordLen; split <;> simp

/-- **T4 — AEAD failure (§5.2).**
"If the decryption fails, the receiver MUST terminate the connection with a "bad_record_mac"
alert."

Proved: if the AEAD rejects a record, `openChecked` (hence `Dir.open`, used for every protected
record) answers `bad_record_mac` (20) and releases nothing; and whatever it does release passed the
Poly1305 tag check as real byte equality (the full 16-byte tag over the received header as
additional data and the ciphertext), and is the ChaCha20 decryption of that ciphertext. -/
theorem T4_bad_record_mac (key iv : ByteArray) (seq : Nat) (hdr body : ByteArray)
    (h : AEAD.openMsg key (nonce iv seq) hdr body = none) :
    openChecked key iv seq hdr body = .error 20 :=
  openChecked_badMac key iv seq hdr body h

theorem T4_released_only_if_authentic (key iv : ByteArray) (seq : Nat) (hdr body c : ByteArray)
    (ty : UInt8) (h : openChecked key iv seq hdr body = .ok (c, ty)) :
    16 ≤ body.size ∧
    body.extract (body.size - 16) body.size =
      AEAD.tag key (nonce iv seq) hdr (body.extract 0 (body.size - 16)) ∧
    parseInner (ChaCha20.encrypt key 1 (nonce iv seq) (body.extract 0 (body.size - 16))) =
      some (c, ty) := by
  obtain ⟨pt, hpt, _, hp, _⟩ := openChecked_ok key iv seq hdr body c ty h
  obtain ⟨h1, h2, h3⟩ := AEAD.openMsg_some _ _ _ _ _ hpt
  exact ⟨h1, h2, h3 ▸ hp⟩

/-- **T5 — inner plaintext (§5.2, §5.4).**
"Implementations MUST limit their scanning to the cleartext returned from the AEAD decryption. If
a receiving implementation does not find a non-zero octet in the cleartext, it MUST terminate the
connection with an "unexpected_message" alert."
"The presence of padding does not change the overall record size limitations: the full encoded
TLSInnerPlaintext MUST NOT exceed 2^14 + 1 octets."

Proved, for `openChecked` (every protected record): a released `(content, type)` comes from a
decrypted plaintext of at most 2^14 + 1 bytes, the type is its last non-zero byte, the content is
everything before it (so at most 2^14 bytes) and everything after it is zero; an all-zero
plaintext gives `unexpected_message` (10); a longer plaintext gives `record_overflow` (22). -/
theorem T5_inner_plaintext (key iv : ByteArray) (seq : Nat) (hdr body c : ByteArray) (ty : UInt8)
    (h : openChecked key iv seq hdr body = .ok (c, ty)) :
    ∃ pt, AEAD.openMsg key (nonce iv seq) hdr body = some pt ∧ pt.size ≤ 2 ^ 14 + 1 ∧
      c.size ≤ 2 ^ 14 ∧
      ∃ i, i < pt.size ∧ c = pt.extract 0 i ∧ ty = byteAt pt i ∧ ty ≠ 0 ∧
        ∀ j, i < j → j < pt.size → byteAt pt j = 0 := by
  obtain ⟨pt, hpt, hs, hp, _, hc, _⟩ := openChecked_ok key iv seq hdr body c ty h
  exact ⟨pt, hpt, hs, hc, parseInner_some pt c ty hp⟩

theorem T5_all_zero (key iv : ByteArray) (seq : Nat) (hdr body pt : ByteArray)
    (h : AEAD.openMsg key (nonce iv seq) hdr body = some pt) (hs : pt.size ≤ 2 ^ 14 + 1)
    (hz : ∀ j, j < pt.size → byteAt pt j = 0) :
    openChecked key iv seq hdr body = .error 10 :=
  openChecked_allzero key iv seq hdr body pt h hs hz

theorem T5_too_long (key iv : ByteArray) (seq : Nat) (hdr body pt : ByteArray)
    (h : AEAD.openMsg key (nonce iv seq) hdr body = some pt) (hs : pt.size > 2 ^ 14 + 1) :
    openChecked key iv seq hdr body = .error 22 :=
  openChecked_overflow key iv seq hdr body pt h hs

/-- **T6 — no empty handshake or alert fragments (§5.1, §5.4).**
"Implementations MUST NOT send Handshake and Alert records that have a zero-length
TLSInnerPlaintext.content; if such a message is received, the receiving implementation MUST
terminate the connection with an "unexpected_message" alert."
"Implementations MUST NOT send zero-length fragments of Handshake types, even if those fragments
contain padding."

Proved: `openChecked` never releases an empty handshake (22) or alert (21) content; and
`checkPlainFragment` (called on unprotected handshake records by `readPlainHs` and
`Server.accept`) answers `unexpected_message` (10) for an empty one. -/
theorem T6_no_empty_fragments (key iv : ByteArray) (seq : Nat) (hdr body c : ByteArray)
    (ty : UInt8) (h : openChecked key iv seq hdr body = .ok (c, ty)) (hty : ty = 21 ∨ ty = 22) :
    c.size ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, hne⟩ := openChecked_ok key iv seq hdr body c ty h
  exact hne hty

theorem T6_plain_fragment (ty : Nat) (b : ByteArray) (hty : ty = 21 ∨ ty = 22) (hb : b.size = 0) :
    checkPlainFragment ty b = some 10 := by
  simp [checkPlainFragment, hty, hb]

/-- **T7 — what a protected record looks like on the wire (§5.1, §5.2, §5.4).**
"[legacy_record_version] MUST be set to 0x0303 for all records generated by a TLS 1.3
implementation other than an initial ClientHello"; "Implementations MUST set the padding octets
to all zeros before encrypting"; "An AEAD algorithm used in TLS 1.3 MUST NOT produce an expansion
greater than 255 octets"; "Application Data records MUST NOT be written to the wire unprotected".

Proved: `sealRecord` (the only function either side uses to write a record after the
ServerHello, through `Dir.seal`/`Dir.sealAll`, apart from the fixed middlebox CCS) writes the
header `23 ‖ 0x0303 ‖ length` with length = content + 1 (type) + 16 (tag), authenticates that
header, and encrypts `content ‖ type` with no (hence all-zero) padding; the AEAD adds exactly 16
bytes; with content ≤ 2^14 the length is within 2^14 + 256. -/
theorem T7_record_format (key iv : ByteArray) (seq : Nat) (ty : UInt8) (c : ByteArray)
    (hc : c.size ≤ 2 ^ 14) :
    sealRecord key iv seq ty c =
      (u8 23 ++ be16 0x0303 ++ be16 (c.size + 17)) ++
        AEAD.sealMsg key (nonce iv seq) (u8 23 ++ be16 0x0303 ++ be16 (c.size + 17))
          (c ++ Record.single ty ++ zeros 0) ∧
    (∀ k n a m, (AEAD.sealMsg k n a m).size = m.size + 16) ∧
    c.size + 17 ≤ 2 ^ 14 + 256 :=
  ⟨sealRecord_eq key iv seq ty c, AEAD.sealMsg_size, by omega⟩

/-- **T8 — change_cipher_spec and unexpected records (§5).**
"An implementation may receive an unencrypted record of type change_cipher_spec consisting of the
single byte value 0x01 at any time after the first ClientHello message has been sent or received
and before the peer's Finished message has been received and MUST simply drop it without further
processing. An implementation which receives any other change_cipher_spec value or which receives
a protected change_cipher_spec record MUST abort the handshake with an "unexpected_message"
alert. If an implementation detects a change_cipher_spec record received before the first
ClientHello message or after the peer's Finished message, it MUST be treated as an unexpected
record type." "If a TLS implementation receives an unexpected record type, it MUST terminate the
connection with an "unexpected_message" alert."

Proved: during the handshake the client and server drop a plaintext CCS only if `isCompatCCS`
holds, i.e. it is exactly the byte 0x01 (`readPlainHs`, the flight loop in `connect`, the
Finished loop in `Server.accept` fail otherwise); after the handshake `readStep` (every record
read by `Conn.read` and `Server.Conn.read`) answers `unexpected_message` (10) to every record
whose outer type is not application_data (23), CCS included, and to any decrypted record whose
inner type is not application data, handshake or alert (a protected CCS included). -/
theorem T8_ccs (b : ByteArray) : isCompatCCS b = true ↔ b.size = 1 ∧ byteAt b 0 = 1 :=
  isCompatCCS_iff b

theorem T8_unexpected_record (d : Dir) (p : Bool) (ty : Nat) (hdr body : ByteArray)
    (hty : ty ≠ 23) : readStep d p (some (ty, hdr, body)) = .fatal 10 := by
  simp [readStep, hty]

theorem T8_unexpected_inner (d : Dir) (p : Bool) (hdr body c : ByteArray) (ity : UInt8) (d' : Dir)
    (h : d.open hdr body = .ok ((c, ity), d')) (h1 : ity ≠ 23) (h2 : ity ≠ 22) (h3 : ity ≠ 21) :
    readStep d p (some (23, hdr, body)) = .fatal 10 := by
  simp [readStep, h, h1, h2, h3]

/-- **T9 — after the handshake: what is released, alerts, closure (§5.1, §5.2, §6, §6.1).**
"Handshake messages MUST NOT be interleaved with other record types."
"a record with an Alert type MUST contain exactly one message."
"If the decryption fails, the receiver MUST terminate the connection with a "bad_record_mac"
alert." "Any data received after a closure alert has been received MUST be ignored."
"the TLS implementation MUST receive a "close_notify" alert before indicating end-of-data to the
application layer."

Proved for `readStep` (called on every record by `Conn.read` and `Server.Conn.read`):
* application data is released only from an application_data record that `Dir.open` (hence
  `openChecked`, T4/T5) authenticated under the current key and sequence number, only when no
  handshake message is half-received, and the sequence number then advances by one;
* AEAD failure is `bad_record_mac` (20);
* `closeNotify` only comes from an authenticated alert record of exactly two bytes whose
  description is 0;
* transport EOF is `truncated`, never end-of-data: the client's `Conn.read` throws
  `truncationError` for it, and returns end-of-data (`none`) only after close_notify, after which it
  reads nothing more (the `closed` flag). (The server reports EOF as a close, see the CSV.) -/
theorem T9_data (d : Dir) (p : Bool) (ty : Nat) (hdr body c : ByteArray) (d' : Dir)
    (h : readStep d p (some (ty, hdr, body)) = .data c d') :
    ty = 23 ∧ p = false ∧ d.seq < 2 ^ 64 ∧
    openChecked d.keys.key d.keys.iv d.seq hdr body = .ok (c, 23) ∧
    d'.seq = d.seq + 1 ∧ d'.keys = d.keys := by
  simp only [readStep] at h
  by_cases hty : ty = 23
  · subst hty
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i c' ity d'' ho
      obtain ⟨hlt, hoc, hs, hk, _⟩ := T2_open d hdr body (c', ity) d'' ho
      by_cases hity : ity = 23
      · subst hity
        cases p
        · simp only [Bool.false_eq_true, ↓reduceIte, ReadEvent.data.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, rfl, hlt, hoc, hs, hk⟩
        · simp at h
      · revert h
        simp only [hity, ↓reduceIte]
        repeat' split
        all_goals simp
  · simp [hty] at h

theorem T9_bad_record_mac (d : Dir) (p : Bool) (hdr body : ByteArray) (hlt : d.seq < 2 ^ 64)
    (h : AEAD.openMsg d.keys.key (nonce d.keys.iv d.seq) hdr body = none) :
    readStep d p (some (23, hdr, body)) = .fatal 20 := by
  have : d.open hdr body = .error 20 := by
    simp [Dir.open, seqLimit, hlt, openChecked_badMac _ _ _ _ _ h]
  simp [readStep, this]

theorem T9_close_notify (d : Dir) (p : Bool) (ty : Nat) (hdr body : ByteArray)
    (h : readStep d p (some (ty, hdr, body)) = .closeNotify) :
    ty = 23 ∧ ∃ c d', openChecked d.keys.key d.keys.iv d.seq hdr body = .ok (c, 21) ∧
      d.open hdr body = .ok ((c, 21), d') ∧ c.size = 2 ∧ rd8 c 1 = 0 := by
  simp only [readStep] at h
  by_cases hty : ty = 23
  · subst hty
    simp only [ne_eq, not_true_eq_false, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i c' ity d'' ho
      obtain ⟨_, hoc, _⟩ := T2_open d hdr body (c', ity) d'' ho
      by_cases h21 : ity = 21
      · subst h21
        simp only [show ¬ (21 : UInt8) = 23 by decide, show ¬ (21 : UInt8) = 22 by decide,
          ↓reduceIte] at h
        split at h
        · cases h
        · rename_i lvl desc hpa
          split at h
          · rename_i hd
            unfold parseAlert at hpa
            split at hpa
            · rename_i hsz
              simp only [Option.some.injEq, Prod.mk.injEq] at hpa
              exact ⟨rfl, c', d'', hoc, ho, hsz, by rw [hpa.2, hd]⟩
            · cases hpa
          · cases h
      · revert h
        simp only [h21, ↓reduceIte]
        repeat' split
        all_goals simp
  · simp [hty] at h

theorem T9_eof (d : Dir) (p : Bool) : readStep d p none = .truncated := rfl

/-- **T9 read contract.** For every input, `readStep` gives `closeNotify` (the only event on
which `Conn.read` returns `none` and `Server.Conn.read` returns `some none`) only for an
authenticated two-byte alert record with description close_notify; transport EOF is `truncated`
(both `read`s throw `truncationError`); every other event is data, post-handshake handshake bytes,
or an error (`peerAlert`, `fatal`: both `read`s throw). -/
theorem T9_read_contract (d : Dir) (p : Bool) (r : Option (Nat × ByteArray × ByteArray)) :
    (readStep d p r = .closeNotify → ∃ hdr body c d', r = some (23, hdr, body) ∧
      d.open hdr body = .ok ((c, 21), d') ∧ c.size = 2 ∧ rd8 c 1 = 0) ∧
    (r = none → readStep d p r = .truncated) := by
  refine ⟨fun h => ?_, fun h => by subst h; rfl⟩
  rcases r with _ | ⟨ty, hdr, body⟩
  · cases h
  · obtain ⟨rfl, c, d', _, ho, hs, hd⟩ := T9_close_notify d p ty hdr body h
    exact ⟨hdr, body, c, d', rfl, ho, hs, hd⟩

/-! ## Key schedule (RFC 8446 §7) -/

theorem rd8_mid (a c : ByteArray) (x : Nat) (hx : x < 256) : rd8 (a ++ u8 x ++ c) a.size = x := by
  rw [ByteArray.append_assoc]
  have := byteAt_append_right a (u8 x ++ c) 0
  rw [Nat.add_zero] at this
  simp only [rd8, this, byteAt_append_left (u8 x) c 0 (by simp)]
  exact rd8_u8 x hx

theorem extract_mid (a m c : ByteArray) : (a ++ m ++ c).extract a.size (a.size + m.size) = m := by
  have := ByteArray.extract_append_size_add' (a := a) (b := m ++ c) (i := 0) (j := m.size) rfl
  rw [Nat.add_zero] at this
  rw [ByteArray.append_assoc, this]
  exact ByteArray.extract_append_eq_left rfl

/-- **T10 — HKDF-Expand-Label encodes `HkdfLabel` exactly (§7.1).**
```
HKDF-Expand-Label(Secret, Label, Context, Length) = HKDF-Expand(Secret, HkdfLabel, Length)
struct { uint16 length = Length; opaque label<7..255> = "tls13 " + Label;
         opaque context<0..255> = Context; } HkdfLabel;
```
Proved: `expandLabel` (used for every key, IV, Finished key and traffic secret) is HKDF-Expand
over `hkdfLabel`, and `hkdfLabel` is that structure: a 2-byte big-endian length, a 1-byte label
length followed by "tls13 " ‖ Label, a 1-byte context length followed by the context — for any
length < 2^16, label < 256 bytes and context < 256 bytes (all values the code uses: lengths 12,
32, labels of at most 18 bytes, contexts of 0 or 32 bytes). Each field reads back from its
position, so different (length, label, context) triples never give the same HkdfLabel. -/
theorem T10_hkdfLabel (len : Nat) (label : String) (ctx : ByteArray) (hlen : len < 65536)
    (hl : (ofString ("tls13 " ++ label)).size < 256) (hc : ctx.size < 256) :
    let L := ofString ("tls13 " ++ label)
    let b := hkdfLabel len label ctx
    (∀ secret, expandLabel secret label ctx len = HKDF.expand secret b len) ∧
    rd16 b 0 = len ∧ rd8 b 2 = L.size ∧ b.extract 3 (3 + L.size) = L ∧
    rd8 b (3 + L.size) = ctx.size ∧ b.extract (4 + L.size) b.size = ctx := by
  intro L b
  have e1 : b = be16 len ++ (u8 L.size ++ L ++ u8 ctx.size ++ ctx) := by
    simp only [b, hkdfLabel, L, ByteArray.append_assoc]
  have e2 : b = be16 len ++ u8 L.size ++ (L ++ u8 ctx.size ++ ctx) := by
    simp only [b, hkdfLabel, L, ByteArray.append_assoc]
  have e3 : b = (be16 len ++ u8 L.size) ++ L ++ (u8 ctx.size ++ ctx) := by
    simp only [b, hkdfLabel, L, ByteArray.append_assoc]
  have e4 : b = (be16 len ++ u8 L.size ++ L) ++ u8 ctx.size ++ ctx := by
    simp only [b, hkdfLabel, L, ByteArray.append_assoc]
  have e5 : b = (be16 len ++ u8 L.size ++ L ++ u8 ctx.size) ++ ctx := by
    simp only [b, hkdfLabel, L]
  have s2 : (be16 len ++ u8 L.size).size = 3 := by simp [ByteArray.size_append]
  have s3 : (be16 len ++ u8 L.size ++ L).size = 3 + L.size := by simp [ByteArray.size_append]
  have s4 : (be16 len ++ u8 L.size ++ L ++ u8 ctx.size).size = 4 + L.size := by
    simp [ByteArray.size_append] <;> omega
  refine ⟨fun _ => rfl, ?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]
    have := rd16_be16 len hlen
    simp only [rd16] at this ⊢
    rw [rd8_append_left _ _ 0 (by simp), rd8_append_left _ _ 1 (by simp)]
    exact this
  · rw [e2]; exact rd8_mid (be16 len) _ L.size hl
  · rw [e3]; have := extract_mid (be16 len ++ u8 L.size) L (u8 ctx.size ++ ctx)
    rwa [s2] at this
  · rw [e4]; have := rd8_mid (be16 len ++ u8 L.size ++ L) ctx ctx.size hc
    rwa [s3] at this
  · rw [e5]
    exact ByteArray.extract_append_eq_right s4.symm (by simp [ByteArray.size_append] <;> omega)

/-- **T11 — the key schedule computes the RFC formulas (§7.1, §7.2, §7.3, §4.4.4).**
```
Derive-Secret(Secret, Label, Messages) = HKDF-Expand-Label(Secret, Label, Transcript-Hash(Messages), Hash.length)
Early Secret = HKDF-Extract(0, 0)            (no PSK)
Handshake Secret = HKDF-Extract(Derive-Secret(Early Secret, "derived", ""), (EC)DHE)
client/server_handshake_traffic_secret = Derive-Secret(Handshake Secret, "c/s hs traffic", ClientHello...ServerHello)
Master Secret = HKDF-Extract(Derive-Secret(Handshake Secret, "derived", ""), 0)
client/server_application_traffic_secret_0 = Derive-Secret(Master Secret, "c/s ap traffic", ClientHello...server Finished)
application_traffic_secret_N+1 = HKDF-Expand-Label(application_traffic_secret_N, "traffic upd", "", Hash.length)
[sender]_write_key = HKDF-Expand-Label(Secret, "key", "", key_length)
[sender]_write_iv  = HKDF-Expand-Label(Secret, "iv", "", iv_length)
finished_key = HKDF-Expand-Label(BaseKey, "finished", "", Hash.length)
verify_data = HMAC(finished_key, Transcript-Hash(Handshake Context, Certificate*, CertificateVerify*))
```
Proved (by unfolding, for all inputs): the functions `connect` and `Server.accept` call are these
formulas with Hash = SHA-256 (`Transcript-Hash(M) = SHA256.hash M`, Hash.length = 32), "0" = 32
zero bytes, HKDF-Extract(salt, IKM) = HMAC(salt, IKM), key_length = 32 and iv_length = 12.
Which transcript is passed where is IO code (`connect`, `Server.accept`): ClientHello ‖
ServerHello for the handshake secrets, through the server Finished for the application secrets
(through CertificateVerify for the server Finished, through the server Finished for the client
Finished); after a HelloRetryRequest, ClientHello1 is replaced by `messageHash` (§4.4.1). -/
theorem T11_key_schedule (shared chsh master t secret baseKey : ByteArray) (label : String)
    (msgs : ByteArray) :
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
    messageHash msgs = hsMsg 254 (SHA256.hash msgs) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Client: ServerHello and HelloRetryRequest (RFC 8446 §4.1.3, §4.1.4, §4.2) -/

theorem extCheck_none (o a t : List Nat) (h : extCheck o a t = none) :
    t.Nodup ∧ ∀ e ∈ t, e ∈ a := by
  unfold extCheck at h
  split at h
  · cases h
  · rename_i hn
    split at h
    · rename_i hf
      refine ⟨by simpa using hn, fun e he => ?_⟩
      have := List.find?_eq_none.mp hf e he
      simpa using this
    · split at h <;> cases h

theorem extCheck_unsupported (o a t : List Nat) (hn : t.Nodup) (hex : ∃ e ∈ t, e ∉ a)
    (hno : ∀ e ∈ t, e ∉ a → e ∉ o) : extCheck o a t = some 110 := by
  unfold extCheck
  simp only [hn, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i hf
    obtain ⟨e, he, hea⟩ := hex
    have := List.find?_eq_none.mp hf e he
    simp_all
  · rename_i e hf
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    have : e ∉ a := by simpa using hp
    simp [hno e hm this]

theorem checkHelloCommon_none (sid : ByteArray) (allowed : List Nat) (sh : ServerHello)
    (h : checkHelloCommon sid allowed sh = none) :
    0x0300 < sh.legacyVersion ∧ 43 ∈ sh.extTypes ∧ sh.version = 0x0304 ∧ sh.sessionIdEcho = sid ∧
    sh.cipherSuite = TLS_CHACHA20_POLY1305_SHA256 ∧ sh.compression = 0 ∧
    extCheck offeredExts allowed sh.extTypes = none := by
  unfold checkHelloCommon at h
  split at h
  · cases h
  · rename_i h1
    split at h
    · simp only at h; split at h <;> cases h
    · rename_i h2
      split at h
      · cases h
      · rename_i h3
        split at h
        · cases h
        · rename_i h4
          split at h
          · cases h
          · rename_i h5
            split at h
            · cases h
            · rename_i h6
              exact ⟨by omega, by simpa using h2, by simpa using h3, by simpa using h4,
                by simpa using h5, by simpa using h6, h⟩

/-- **T12 — the client accepts a ServerHello only if (§4.1.3, §4.1.4, §4.2, §4.2.1, §4.2.8,
Appendix D.5):**
"A client which receives a legacy_session_id_echo field that does not match what it sent in the
ClientHello MUST abort the handshake with an "illegal_parameter" alert." "A client which receives
a cipher suite that was not offered MUST abort the handshake with an "illegal_parameter" alert."
"legacy_compression_method: A single byte which MUST have the value 0." "All TLS 1.3 ServerHello
messages MUST contain the "supported_versions" extension." "If the "supported_versions" extension
in the ServerHello contains a version not offered by the client or contains a version prior to
TLS 1.3, the client MUST abort the handshake with an "illegal_parameter" alert." "Upon receiving
such an extension [one not offered], an endpoint MUST abort the handshake with an
"unsupported_extension" alert." "There MUST NOT be more than one extension of the same type in a
given extension block." "the client MUST verify that the selected NamedGroup in the ServerHello
is the same as that in the HelloRetryRequest." "Upon receiving the ServerHello, clients MUST check
that the cipher suite supplied in the ServerHello is the same as that in the HelloRetryRequest."
"Any endpoint receiving a Hello message with ... ServerHello.legacy_version set to 0x0300 MUST
abort the handshake with a "protocol_version" alert."

Proved: `helloStep` (called by `connect` on the ServerHello, and on the ServerHello after a
HelloRetryRequest; anything but `proceed` aborts) answers `proceed` only for a ServerHello that is
not a HelloRetryRequest, with legacy_version above 0x0300, a supported_versions extension
selecting 0x0304, our session id echoed, our only cipher suite, compression 0, no duplicate
extension and no extension other than supported_versions and key_share, a key share for the group
of the share we sent (after a HelloRetryRequest: the group it asked for), and — after a
HelloRetryRequest — the same cipher suite as the HelloRetryRequest. -/
theorem T12_serverHello_accepted (sid : ByteArray) (g : Nat) (hrr : Option ServerHello)
    (sh : ServerHello) (h : helloStep sid g hrr sh = .proceed) :
    sh.isHRR = false ∧ 0x0300 < sh.legacyVersion ∧ 43 ∈ sh.extTypes ∧ sh.version = 0x0304 ∧
    sh.sessionIdEcho = sid ∧ sh.cipherSuite = TLS_CHACHA20_POLY1305_SHA256 ∧ sh.compression = 0 ∧
    sh.extTypes.Nodup ∧ (∀ e ∈ sh.extTypes, e = 43 ∨ e = 51) ∧ 51 ∈ sh.extTypes ∧
    sh.keyShareGroup = g ∧ (∀ h0, hrr = some h0 → sh.cipherSuite = h0.cipherSuite) := by
  unfold helloStep at h
  split at h
  · revert h
    repeat' split
    all_goals simp
  · rename_i hH
    split at h
    · cases h
    · rename_i hc
      obtain ⟨hlv, h43, hv, hsid, hcs, hcomp, hext⟩ := checkHelloCommon_none _ _ _ hc
      obtain ⟨hnd, hall⟩ := extCheck_none _ _ _ hext
      split at h
      · cases h
      · rename_i h51
        split at h
        · cases h
        · rename_i hg
          refine ⟨by simpa using hH, hlv, h43, hv, hsid, hcs, hcomp, hnd, ?_, by simpa using h51,
            by simpa using hg, ?_⟩
          · intro e he; have := hall e he; simpa using this
          · intro h0 hh
            subst hh
            simp only at h
            split at h
            · cases h
            · rename_i hcs'; simpa using hcs'

/-- **T13 — downgrade protection (§4.1.3).**
"TLS 1.3 clients receiving a ServerHello indicating TLS 1.2 or below MUST check that the last 8
bytes are not equal to either of these values. ... If a match is found, the client MUST abort the
handshake with an "illegal_parameter" alert."

Proved: a ServerHello without supported_versions (i.e. one indicating TLS 1.2 or below) whose
random ends in `DOWNGRD\x01` or `DOWNGRD\x00` makes `helloStep` abort with `illegal_parameter`
(47); without the sentinel it aborts with `protocol_version` (70) (Appendix D.1: the client only
offers TLS 1.3). By T12 no such ServerHello is ever accepted. -/
theorem T13_downgrade (sid : ByteArray) (g : Nat) (hrr : Option ServerHello) (sh : ServerHello)
    (hH : sh.isHRR = false) (hlv : 0x0300 < sh.legacyVersion) (h43 : 43 ∉ sh.extTypes)
    (hs : sh.random.extract 24 32 = downgradeTLS12 ∨ sh.random.extract 24 32 = downgradeTLS11) :
    helloStep sid g hrr sh = .abort 47 := by
  have hc : checkHelloCommon sid [43, 51] sh = some 47 := by
    have : ¬ sh.legacyVersion ≤ 0x0300 := by omega
    simp [checkHelloCommon, this, h43, hs]
  simp [helloStep, hH, hc]

theorem T13_tls12 (sid : ByteArray) (g : Nat) (hrr : Option ServerHello) (sh : ServerHello)
    (hH : sh.isHRR = false) (hlv : 0x0300 < sh.legacyVersion) (h43 : 43 ∉ sh.extTypes)
    (hs : ¬ (sh.random.extract 24 32 = downgradeTLS12 ∨ sh.random.extract 24 32 = downgradeTLS11)) :
    helloStep sid g hrr sh = .abort 70 := by
  have hc : checkHelloCommon sid [43, 51] sh = some 70 := by
    have : ¬ sh.legacyVersion ≤ 0x0300 := by omega
    simp only [checkHelloCommon, this, ↓reduceIte]
    simp only [List.contains_eq_mem, h43, decide_false, Bool.not_false, ↓reduceIte, hs]
  simp [helloStep, hH, hc]

theorem T13_ssl3 (sid : ByteArray) (g : Nat) (hrr : Option ServerHello) (sh : ServerHello)
    (hH : sh.isHRR = false) (hlv : sh.legacyVersion ≤ 0x0300) :
    helloStep sid g hrr sh = .abort 70 := by
  simp [helloStep, checkHelloCommon, hH, hlv]

/-- **T14 — HelloRetryRequest (§4.1.4, §4.2.8, §4.2.2).**
"If a client receives a second HelloRetryRequest in the same connection ..., it MUST abort the
handshake with an "unexpected_message" alert." "Clients MUST abort the handshake with an
"illegal_parameter" alert if the HelloRetryRequest would not result in any change in the
ClientHello." "Upon receipt of a HelloRetryRequest, the client MUST check the legacy_version,
legacy_session_id_echo, cipher_suite, and legacy_compression_method as specified in Section 4.1.3
and then process the extensions, starting with determining the version using
"supported_versions"." "the client MUST verify that (1) the selected_group field corresponds to a
group which was provided in the "supported_groups" extension in the original ClientHello and (2)
the selected_group field does not correspond to a group which was provided in the "key_share"
extension in the original ClientHello. If either of these checks fails, then the client MUST
abort the handshake with an "illegal_parameter" alert."

Proved for `helloStep` (called by `connect` on the first ServerHello-type message; on `retry` it
sends a second ClientHello with a share for the returned group — a new share only if the group
changed — and the cookie extension copied unchanged (`clientHello ... cookie`), and calls
`helloStep` again with the HelloRetryRequest as `hrr`):
* a HelloRetryRequest after a HelloRetryRequest is `unexpected_message` (10);
* `retry` only after all ServerHello checks passed (version, session id, suite, compression,
  extensions: only supported_versions, key_share, cookie, no duplicates), and either with a
  key_share for X25519 or P-256 (our supported_groups) that is not the group we already sent, or
  without key_share but with a cookie (the ClientHello then changes by the cookie);
* a HelloRetryRequest that would not change the ClientHello is `illegal_parameter` (47). -/
theorem T14_second_hrr (sid : ByteArray) (g : Nat) (h0 sh : ServerHello) (hH : sh.isHRR = true) :
    helloStep sid g (some h0) sh = .abort 10 := by
  simp [helloStep, hH]

theorem T14_retry (sid : ByteArray) (g g' : Nat) (sh : ServerHello) (cookie : Option ByteArray)
    (h : helloStep sid g none sh = .retry g' cookie) :
    sh.isHRR = true ∧ 0x0300 < sh.legacyVersion ∧ sh.version = 0x0304 ∧ sh.sessionIdEcho = sid ∧
    sh.cipherSuite = TLS_CHACHA20_POLY1305_SHA256 ∧ sh.compression = 0 ∧ sh.extTypes.Nodup ∧
    (∀ e ∈ sh.extTypes, e = 43 ∨ e = 51 ∨ e = 44) ∧ cookie = sh.cookie ∧
    ((51 ∈ sh.extTypes ∧ g' = sh.keyShareGroup ∧ (g' = GROUP_X25519 ∨ g' = GROUP_SECP256R1) ∧
        g' ≠ g) ∨
     (51 ∉ sh.extTypes ∧ g' = g ∧ sh.cookie.isSome = true)) := by
  unfold helloStep at h
  split at h
  · rename_i hH
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
    split at h
    · cases h
    · rename_i hc
      obtain ⟨hlv, _, hv, hsid, hcs, hcomp, hext⟩ := checkHelloCommon_none _ _ _ hc
      obtain ⟨hnd, hall⟩ := extCheck_none _ _ _ hext
      have hall' : ∀ e ∈ sh.extTypes, e = 43 ∨ e = 51 ∨ e = 44 := by
        intro e he; have := hall e he; simpa using this
      split at h
      · rename_i h51
        split at h
        · cases h
        · rename_i hgrp
          split at h
          · cases h
          · rename_i hne
            simp only [HelloStep.retry.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact ⟨hH, hlv, hv, hsid, hcs, hcomp, hnd, hall', rfl,
              Or.inl ⟨by simpa using h51, rfl, Decidable.not_not.mp hgrp, hne⟩⟩
      · rename_i h51
        split at h
        · rename_i hck
          simp only [HelloStep.retry.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨hH, hlv, hv, hsid, hcs, hcomp, hnd, hall', rfl,
            Or.inr ⟨by simpa using h51, rfl, hck⟩⟩
        · cases h
  · revert h
    repeat' split
    all_goals simp

theorem T14_no_change (sid : ByteArray) (g : Nat) (sh : ServerHello) (hH : sh.isHRR = true)
    (hc : checkHelloCommon sid [43, 51, 44] sh = none)
    (hsame : (51 ∈ sh.extTypes ∧ sh.keyShareGroup = g) ∨ (51 ∉ sh.extTypes ∧ sh.cookie = none)) :
    helloStep sid g none sh = .abort 47 := by
  simp only [helloStep, hH, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, hc]
  rcases hsame with ⟨h51, hg⟩ | ⟨h51, hck⟩
  · subst hg
    by_cases hx : sh.keyShareGroup = GROUP_X25519 ∨ sh.keyShareGroup = GROUP_SECP256R1
    · simp [h51, hx]
    · simp [h51, hx]
  · simp [h51, hck]

/-! ## Client: the server's encrypted flight (RFC 8446 §4.3, §4.4, Appendix A) -/

/-- `flightStep` moves exactly along `clientStep`. -/
theorem flightStep_clientStep (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (f f' : Flight) (ty : Nat) (b : ByteArray) (h : flightStep s v f ty b = .ok f') :
    clientStep f.st ty = some f'.st := by
  revert h
  unfold flightStep
  cases hst : f.st
  all_goals simp only [clientStep]
  all_goals (repeat' split) <;> (intro h) <;> (cases h <;> simp_all)

theorem flightStep_waitEE (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (f f' : Flight) (ty : Nat) (b : ByteArray) (h : flightStep s v f ty b = .ok f')
    (hst : f.st = .waitEE) :
    ty = 8 ∧ checkEncryptedExtensions b = none ∧ f'.st = .waitCertCR ∧
    f'.transcript = f.transcript ++ hsMsg 8 b ∧ f'.certs = f.certs ∧ f'.leaf = f.leaf := by
  simp only [flightStep, hst] at h
  split at h
  · cases h
  · rename_i hty
    have hty : ty = 8 := by simpa using hty
    subst hty
    split at h
    · cases h
    · rename_i hee
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨rfl, hee, rfl, rfl, rfl, rfl⟩

theorem flightStep_waitCert (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (f f' : Flight) (ty : Nat) (b : ByteArray) (h : flightStep s v f ty b = .ok f')
    (hst : f.st = .waitCertCR) :
    ty = 11 ∧ (∃ certs, certificateChain b = .ok certs ∧ f'.certs = certs ∧
      ∀ val, v = some val → ∃ l, val certs = .ok l ∧ f'.leaf = some l) ∧
    f'.st = .waitCV ∧ f'.transcript = f.transcript ++ hsMsg 11 b := by
  simp only [flightStep, hst] at h
  split at h
  · cases h
  · rename_i hty
    have hty : ty = 11 := by simpa using hty
    subst hty
    split at h
    · cases h
    · rename_i certs hcc
      split at h
      · simp only [Except.ok.injEq] at h
        subst h
        exact ⟨rfl, ⟨certs, hcc, rfl, fun val hv => (by cases hv)⟩, rfl, rfl⟩
      · rename_i val
        split at h
        · cases h
        · rename_i l hl
          simp only [Except.ok.injEq] at h
          subst h
          exact ⟨rfl, ⟨certs, hcc, rfl, fun val' hv => (by obtain rfl := Option.some.inj hv; exact ⟨l, hl, rfl⟩)⟩, rfl, rfl⟩

theorem flightStep_waitCV (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (f f' : Flight) (ty : Nat) (b : ByteArray) (h : flightStep s v f ty b = .ok f')
    (hst : f.st = .waitCV) :
    ty = 15 ∧ (∀ val, v = some val → ∃ l, f.leaf = some l ∧
      checkCertVerify l.key f.transcript b = none) ∧
    f'.st = .waitFinished ∧ f'.transcript = f.transcript ++ hsMsg 15 b ∧ f'.certs = f.certs ∧
    f'.leaf = f.leaf := by
  simp only [flightStep, hst] at h
  split at h
  · cases h
  · rename_i hty
    have hty : ty = 15 := by simpa using hty
    subst hty
    split at h
    · simp only [Except.ok.injEq] at h
      subst h
      exact ⟨rfl, fun val hv => (by cases hv), rfl, rfl, rfl, rfl⟩
    · cases h
    · rename_i val l hl
      split at h
      · cases h
      · rename_i hcv
        simp only [Except.ok.injEq] at h
        subst h
        exact ⟨rfl, fun val' hv => ⟨l, hl, hcv⟩, rfl, rfl, rfl, rfl⟩

theorem flightStep_waitFinished (s : ByteArray)
    (v : Option (List ByteArray → Except String X509.Cert))
    (f f' : Flight) (ty : Nat) (b : ByteArray) (h : flightStep s v f ty b = .ok f')
    (hst : f.st = .waitFinished) :
    ty = 20 ∧ checkFinished s f.transcript b = none ∧ f'.st = .connected ∧
    f'.transcript = f.transcript ++ hsMsg 20 b ∧ f'.certs = f.certs ∧ f'.leaf = f.leaf := by
  simp only [flightStep, hst] at h
  split at h
  · cases h
  · rename_i hty
    have hty : ty = 20 := by simpa using hty
    subst hty
    split at h
    · cases h
    · rename_i hfin
      simp only [Except.ok.injEq] at h
      subst h
      exact ⟨rfl, hfin, rfl, rfl, rfl, rfl⟩

theorem flightStep_connected (s : ByteArray)
    (v : Option (List ByteArray → Except String X509.Cert))
    (f f' : Flight) (ty : Nat) (b : ByteArray) (hst : f.st = .connected) :
    flightStep s v f ty b ≠ .ok f' := by
  simp [flightStep, hst]

/-- **T15a — handshake message order (§4, §4.3.1, §4.4.3, Appendix A).**
"Protocol messages MUST be sent in the order defined in Section 4.4.1 and shown in the diagrams in
Section 2. A peer which receives a handshake message in an unexpected order MUST abort the
handshake with an "unexpected_message" alert."

Proved: the client's transition table `clientStep` reaches `connected` from `waitEE` exactly on
the RFC sequence EncryptedExtensions, Certificate, CertificateVerify, Finished; every other message
type in any state is refused (`flightStep` then answers `unexpected_message`, 10). -/
def clientRun : CState → List Nat → Option CState
  | st, [] => some st
  | st, t :: ts => (clientStep st t).bind (clientRun · ts)

theorem T15_order (ts : List Nat) : clientRun .waitEE ts = some .connected ↔ ts = [8, 11, 15, 20] := by
  constructor
  · intro h
    match ts, h with
    | [], h => simp [clientRun] at h
    | [a], h => by_cases ha : a = 8 <;> simp_all [clientRun, clientStep]
    | [a, b], h =>
      by_cases ha : a = 8 <;> by_cases hb : b = 11 <;> simp_all [clientRun, clientStep]
    | [a, b, c], h =>
      by_cases ha : a = 8 <;> by_cases hb : b = 11 <;> by_cases hc : c = 15 <;>
        simp_all [clientRun, clientStep]
    | [a, b, c, d], h =>
      by_cases ha : a = 8 <;> by_cases hb : b = 11 <;> by_cases hc : c = 15 <;>
        by_cases hd : d = 20 <;> simp_all [clientRun, clientStep]
    | a :: b :: c :: d :: e :: rest, h =>
      exfalso
      by_cases ha : a = 8 <;> by_cases hb : b = 11 <;> by_cases hc : c = 15 <;>
        by_cases hd : d = 20 <;> simp_all [clientRun, clientStep]
  · rintro rfl; rfl

theorem T15_unexpected (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (f : Flight) (ty : Nat) (b : ByteArray) (h : clientStep f.st ty = none) :
    ∃ msg, flightStep s v f ty b = .error (10, msg) := by
  revert h
  unfold flightStep clientStep
  cases f.st <;> simp only <;> (try split) <;> simp_all

/-- **T15b — the client's view of the server's flight (§4.3.1, §4.4.2, §4.4.3, §4.4.4).**
"The client MUST check EncryptedExtensions for the presence of any forbidden extensions and if any
are found MUST abort the handshake with an "illegal_parameter" alert." "If the server supplies an
empty Certificate message, the client MUST abort the handshake with a "decode_error" alert." "The
receiver of a CertificateVerify message MUST verify the signature field. If the verification
fails, the receiver MUST terminate the handshake with a "decrypt_error" alert." "Recipients of
Finished messages MUST verify that the contents are correct and if incorrect MUST terminate the
connection with a "decrypt_error" alert."

Proved: if `flightRun` (the IO loop in `connect` runs `flightStep` on each message until
`connected` and then returns the connection; any error aborts) reaches `connected` from the
transcript `t0` (ClientHello … ServerHello), then the messages were exactly EncryptedExtensions,
Certificate, CertificateVerify, Finished; EncryptedExtensions passed `checkEncryptedExtensions`;
the Certificate message held a non-empty chain (`certificateChain`); unless `insecure`, the
chain passed `validate` (in `connect`: `X509.validate roots · host now`), the resulting leaf is
the connection's `leaf`, and the CertificateVerify verified under the leaf key over the transcript
through Certificate (`checkCertVerify`, see T17); and the Finished body is exactly
`finishedVerify serverHs` over the transcript through CertificateVerify (T16). -/
theorem T15_flight (s : ByteArray) (v : Option (List ByteArray → Except String X509.Cert))
    (t0 : ByteArray) (ms : List (Nat × ByteArray)) (f : Flight)
    (h : flightRun s v { transcript := t0 } ms = .ok f) (hc : f.st = .connected) :
    ∃ ee cert cv fin, ms = [(8, ee), (11, cert), (15, cv), (20, fin)] ∧
      checkEncryptedExtensions ee = none ∧
      (∃ certs, certificateChain cert = .ok certs ∧ certs ≠ [] ∧ f.certs = certs ∧
        ∀ val, v = some val → ∃ leaf, val certs = .ok leaf ∧ f.leaf = some leaf ∧
          checkCertVerify leaf.key (t0 ++ hsMsg 8 ee ++ hsMsg 11 cert) cv = none) ∧
      fin = finishedVerify s (t0 ++ hsMsg 8 ee ++ hsMsg 11 cert ++ hsMsg 15 cv) ∧
      f.transcript = t0 ++ hsMsg 8 ee ++ hsMsg 11 cert ++ hsMsg 15 cv ++ hsMsg 20 fin := by
  rcases ms with _ | ⟨⟨ty1, b1⟩, ms⟩
  · simp only [flightRun, Except.ok.injEq] at h; subst h; simp at hc
  simp only [flightRun] at h
  split at h; · cases h
  rename_i f1 h1
  obtain ⟨rfl, hee, s1, t1, c1, l1⟩ := flightStep_waitEE s v _ f1 _ _ h1 rfl
  rcases ms with _ | ⟨⟨ty2, b2⟩, ms⟩
  · simp only [flightRun, Except.ok.injEq] at h; subst h; simp [s1] at hc
  simp only [flightRun] at h
  split at h; · cases h
  rename_i f2 h2
  obtain ⟨rfl, ⟨certs, hcc, c2, hval⟩, s2, t2⟩ := flightStep_waitCert s v f1 f2 _ _ h2 s1
  rcases ms with _ | ⟨⟨ty3, b3⟩, ms⟩
  · simp only [flightRun, Except.ok.injEq] at h; subst h; simp [s2] at hc
  simp only [flightRun] at h
  split at h; · cases h
  rename_i f3 h3
  obtain ⟨rfl, hcv, s3, t3, c3, l3⟩ := flightStep_waitCV s v f2 f3 _ _ h3 s2
  rcases ms with _ | ⟨⟨ty4, b4⟩, ms⟩
  · simp only [flightRun, Except.ok.injEq] at h; subst h; simp [s3] at hc
  simp only [flightRun] at h
  split at h; · cases h
  rename_i f4 h4
  obtain ⟨rfl, hfin, s4, t4, c4, l4⟩ := flightStep_waitFinished s v f3 f4 _ _ h4 s3
  rcases ms with _ | ⟨⟨ty5, b5⟩, ms⟩
  · simp only [flightRun, Except.ok.injEq] at h
    subst h
    have hcne : certs ≠ [] := by
      intro he; subst he
      unfold certificateChain at hcc
      split at hcc
      · cases hcc
      · split at hcc
        · cases hcc
        · split at hcc
          · cases hcc
          · rename_i hne; simp at hcc; subst hcc; simp at hne
    have hf := (ctEq_iff _ _).mp (by
      unfold checkFinished at hfin; split at hfin; · assumption
      · cases hfin)
    refine ⟨b1, b2, b3, b4, rfl, hee, ⟨certs, hcc, hcne, by rw [c4, c3, c2], ?_⟩, ?_, ?_⟩
    · intro val hv
      obtain ⟨l, hl, hl2⟩ := hval val hv
      obtain ⟨l', hl', hcv'⟩ := hcv val hv
      rw [hl2] at hl'
      cases hl'
      exact ⟨l, hl, by rw [l4, l3, hl2], by rw [t2, t1] at hcv'; simpa using hcv'⟩
    · rw [hf, t3, t2, t1]
    · rw [t4, t3, t2, t1]
  · simp only [flightRun] at h
    split at h
    · cases h
    · rename_i f5 h5
      exact absurd h5 (flightStep_connected s v f4 f5 _ _ s4)

/-- **T16 — Finished verification (§4.4.4).**
"Recipients of Finished messages MUST verify that the contents are correct and if incorrect MUST
terminate the connection with a "decrypt_error" alert."

Proved: `checkFinished` (used by the client in `flightStep` for the server Finished, and by the
server in `Server.accept` for the client Finished, which then sends `decrypt_error` and fails)
accepts exactly when the received body is byte-for-byte `verify_data =
HMAC(finished_key, Transcript-Hash(...))` (`finishedVerify`, T11), and otherwise answers
`decrypt_error` (51). The comparison is `ctEq`, proved to be real equality (`ctEq_iff`). -/
theorem T16_finished (baseKey transcript body : ByteArray) :
    (checkFinished baseKey transcript body = none ↔
      body = hmac (expandLabel baseKey "finished" ByteArray.empty 32) (SHA256.hash transcript)) ∧
    (checkFinished baseKey transcript body = none ∨
      checkFinished baseKey transcript body = some 51) := by
  constructor
  · unfold checkFinished
    split
    · rename_i hc; exact ⟨fun _ => (ctEq_iff _ _).mp hc, fun _ => rfl⟩
    · rename_i hc
      refine ⟨fun h => (by cases h), fun he => absurd ((ctEq_iff _ _).mpr he) hc⟩
  · unfold checkFinished; split <;> simp

theorem verifyCV_scheme (key : X509.PubKey) (scheme : Nat) (sig th : ByteArray)
    (h : X509.verifyCertificateVerify key scheme sig th = true) :
    scheme ∈ [0x0403, 0x0503, 0x0804, 0x0805, 0x0806] := by
  revert h
  unfold X509.verifyCertificateVerify
  split <;> simp

/-- **T17 — CertificateVerify (§4.4.3).**
The signed content is "The digital signature is then computed over the concatenation of: - A
string that consists of octet 32 (0x20) repeated 64 times - The context string - A single 0 byte
which serves as the separator - The content to be signed", with context string "TLS 1.3, server
CertificateVerify" and content Transcript-Hash(Handshake Context, Certificate).
"The receiver of a CertificateVerify message MUST verify the signature field. If the verification
fails, the receiver MUST terminate the handshake with a "decrypt_error" alert." "RSA signatures
MUST use an RSASSA-PSS algorithm, regardless of whether RSASSA-PKCS1-v1_5 algorithms appear in
"signature_algorithms". The SHA-1 algorithm MUST NOT be used in any signatures of
CertificateVerify messages."

Proved: `X509.certVerifyContent` is exactly 64 × 0x20 ‖ "TLS 1.3, server CertificateVerify" ‖
0x00 ‖ hash; `checkCertVerify` (called by `flightStep`, T15b) accepts only if the message parses
and `X509.verifyCertificateVerify` accepts the signature under the given key over
`certVerifyContent (SHA256.hash transcript)`, with a scheme among ECDSA P-256/SHA-256,
P-384/SHA-384 and RSA-PSS-RSAE SHA-256/384/512 (no PKCS#1 v1.5, no SHA-1); otherwise
`decrypt_error` (51), or `decode_error` (50) if it does not parse. (Whether the signature
primitives are correct is outside this theorem: see the signature vectors.) -/
theorem T17_certificate_verify (key : X509.PubKey) (transcript body : ByteArray)
    (th : ByteArray) :
    X509.certVerifyContent th =
      ⟨Array.replicate 64 0x20⟩ ++ ofString "TLS 1.3, server CertificateVerify" ++ u8 0 ++ th ∧
    (checkCertVerify key transcript body = none →
      ∃ scheme sig, Parser.run parseCertVerify body = .ok (scheme, sig) ∧
        X509.verifyCertificateVerify key scheme sig (SHA256.hash transcript) = true ∧
        scheme ∈ [0x0403, 0x0503, 0x0804, 0x0805, 0x0806]) ∧
    (checkCertVerify key transcript body = none ∨ checkCertVerify key transcript body = some 51 ∨
      checkCertVerify key transcript body = some 50) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [X509.certVerifyContent, mapBytes, zeros]
  · intro h
    unfold checkCertVerify at h
    split at h
    · cases h
    · rename_i scheme sig hp
      split at h
      · rename_i hv
        exact ⟨scheme, sig, hp, hv, verifyCV_scheme _ _ _ _ hv⟩
      · cases h
  · unfold checkCertVerify; split
    · simp
    · split <;> simp

/-- **T18 — the server's Certificate message (§4.4.2, §4.4.2.4).**
"The server's certificate_list MUST always be non-empty." "If the server supplies an empty
Certificate message, the client MUST abort the handshake with a "decode_error" alert."
"certificate_request_context: ... in the case of server authentication, this field SHALL be zero
length."

Proved: `certificateChain` (called by `flightStep` on the Certificate message, T15b) returns a
non-empty list only, from a message with an empty context; an empty list or an unparsable
message is `decode_error` (50), a non-empty context `illegal_parameter` (47). -/
theorem T18_certificate (body : ByteArray) (certs : List ByteArray)
    (h : certificateChain body = .ok certs) :
    certs ≠ [] ∧ ∃ ctx, Parser.run parseCertificateCtx body = .ok (ctx, certs) ∧ ctx.size = 0 := by
  unfold certificateChain at h
  split at h
  · cases h
  · rename_i ctx cs hp
    split at h
    · cases h
    · rename_i hctx
      split at h
      · cases h
      · rename_i hne
        simp only [Except.ok.injEq] at h
        subst h
        exact ⟨by simpa using hne, ctx, hp, by simpa using hctx⟩

theorem T18_empty (body : ByteArray) (ctx : ByteArray)
    (hp : Parser.run parseCertificateCtx body = .ok (ctx, [])) (hctx : ctx.size = 0) :
    certificateChain body = .error 50 := by
  simp [certificateChain, hp, hctx]

/-- **T19 — extension rules (§4.2, §4.3.1).**
"Implementations MUST NOT send extension responses if the remote endpoint did not send the
corresponding extension requests, with the exception of the "cookie" extension in the
HelloRetryRequest. Upon receiving such an extension, an endpoint MUST abort the handshake with an
"unsupported_extension" alert." "If an implementation receives an extension which it recognizes
and which is not specified for the message in which it appears, it MUST abort the handshake with
an "illegal_parameter" alert." "There MUST NOT be more than one extension of the same type in a
given extension block." "The client MUST check EncryptedExtensions for the presence of any
forbidden extensions and if any are found MUST abort the handshake with an "illegal_parameter"
alert."

Proved for `extCheck` (used by `helloStep` for ServerHello and HelloRetryRequest and by
`checkEncryptedExtensions` for EncryptedExtensions): it accepts only an extension block with no
duplicate type in which every type is allowed for the message; if there is no duplicate and some
type is not allowed, the answer is `unsupported_extension` (110) when the first such type was not
offered by us and `illegal_parameter` (47) otherwise; a block with a duplicate gets
`illegal_parameter`. Every extension allowed in ServerHello, HelloRetryRequest (except the
cookie) and EncryptedExtensions is one we offer. -/
theorem T19_extensions (o a t : List Nat) :
    (extCheck o a t = none → t.Nodup ∧ ∀ e ∈ t, e ∈ a) ∧
    (¬ t.Nodup → extCheck o a t = some 47) ∧
    (t.Nodup → (∃ e ∈ t, e ∉ a) → (∀ e ∈ t, e ∉ a → e ∉ o) → extCheck o a t = some 110) ∧
    (∀ e ∈ [43, 51] ++ eeAllowed, e ∈ offeredExts) := by
  refine ⟨extCheck_none o a t, fun hn => by simp [extCheck, hn], extCheck_unsupported o a t, ?_⟩
  decide

/-! ## Both sides: after the handshake (RFC 8446 §4.6.3, §4.2.x) -/

/-- **T20 — KeyUpdate and other post-handshake messages (§4.6.3, §5.1, §4.6.2, §4.5, §4.1.2).**
"If an implementation receives any other value [of request_update], it MUST terminate the
connection with an "illegal_parameter" alert." "Implementations MUST verify that all messages
immediately preceding a key change align with a record boundary; if not, then they MUST terminate
the connection with an "unexpected_message" alert." "A client that receives a CertificateRequest
message without having sent the "post_handshake_auth" extension MUST send an
"unexpected_message" fatal alert." "Servers MUST NOT send this message [EndOfEarlyData], and
clients receiving it MUST terminate the connection with an "unexpected_message" alert." "if a
server has negotiated TLS 1.3 and receives a ClientHello at any other time, it MUST terminate the
connection with an "unexpected_message" alert."

Proved for `postHandshake` (called on every post-handshake message by both
`handlePostHandshake`s; on `keyUpdate` they switch the receiving key, and on a request send a
KeyUpdate under the old sending key before switching it): a KeyUpdate is acted on only if it is
the last message of its record and its body is the single byte 0 or 1; any other byte is
`illegal_parameter` (47); every message type other than KeyUpdate (and, for the client,
NewSessionTicket) is `unexpected_message` (10). -/
theorem T20_post_handshake (acceptTickets : Bool) (ty : Nat) (body rest : ByteArray) :
    (∀ r, postHandshake acceptTickets ty body rest = .keyUpdate r →
      ty = 24 ∧ rest.size = 0 ∧ body.size = 1 ∧
      ((byteAt body 0 = 0 ∧ r = false) ∨ (byteAt body 0 = 1 ∧ r = true))) ∧
    (ty = 24 → rest.size ≠ 0 → postHandshake acceptTickets ty body rest = .fatal 10) ∧
    (ty = 24 → rest.size = 0 → body.size = 1 → byteAt body 0 ≠ 0 → byteAt body 0 ≠ 1 →
      postHandshake acceptTickets ty body rest = .fatal 47) ∧
    (ty ≠ 24 → ¬ (ty = 4 ∧ acceptTickets = true) →
      postHandshake acceptTickets ty body rest = .fatal 10) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r h
    unfold postHandshake at h
    split at h
    · cases h
    · split at h
      · rename_i h24
        split at h
        · cases h
        · rename_i hr
          split at h
          · rename_i r' hk
            simp only [PostHs.keyUpdate.injEq] at h
            subst h
            unfold parseKeyUpdate at hk
            split at hk
            · cases hk
            · rename_i hs
              split at hk
              · rename_i h0; cases hk
                exact ⟨h24, by simpa using hr, by simpa using hs, Or.inl ⟨h0, rfl⟩⟩
              · split at hk
                · rename_i _ h1; cases hk
                  exact ⟨h24, by simpa using hr, by simpa using hs, Or.inr ⟨h1, rfl⟩⟩
                · cases hk
          · cases h
      · cases h
  · intro h24 hr
    subst h24
    simp [postHandshake, hr]
  · intro h24 hr hs h0 h1
    subst h24
    simp [postHandshake, parseKeyUpdate, hr, hs, h0, h1]
  · intro h24 h4
    simp [postHandshake, h24, h4]

/-- **T21 — X25519 shared secret checks (§7.4.2, §4.2.8.2).**
"Implementations MUST check whether the computed Diffie-Hellman shared secret is the all-zero
value and abort if so, as described in Section 6 of [RFC7748]."

Proved: `x25519Shared` (the client's X25519 share function from `mkShare`, and the server's in
`Server.accept`; `none` aborts the handshake) returns a secret only for a 32-byte peer share, and
never the all-zero value. -/
theorem T21_x25519 (priv peer z : ByteArray) (h : x25519Shared priv peer = some z) :
    peer.size = 32 ∧ z = X25519.x25519 priv peer ∧ z ≠ zeros 32 := by
  unfold x25519Shared at h
  split at h
  · cases h
  · rename_i hs
    simp only at h
    split at h
    · cases h
    · rename_i hz
      simp only [Option.some.injEq] at h
      subst h
      exact ⟨by simpa using hs, rfl, hz⟩

/-- **T22 — what the client offers (§4.1.2, §4.2.1, §4.2.3, §4.2.8, §9.1, Appendix D.5).**
"the legacy_version field MUST be set to 0x0303"; "For every TLS 1.3 ClientHello, this vector
[legacy_compression_methods] MUST contain exactly one byte, set to zero"; "Implementations of this
specification MUST send this extension [supported_versions] in the ClientHello containing all
versions of TLS which they are prepared to negotiate"; "Clients MUST NOT offer multiple
KeyShareEntry values for the same group"; "In particular, MD5 [SLOTH], SHA-224, and DSA MUST NOT
be used"; "Implementations MUST NOT send a ClientHello.legacy_version ... set to 0x0300 or less".

Proved: `clientHelloBody` (the only ClientHello `connect` sends) is legacy_version 0x0303, the
random, the session id, the single suite TLS_CHACHA20_POLY1305_SHA256, compression methods
`[0]`, and extensions server_name, supported_groups = [X25519, P-256], signature_algorithms,
ALPN, supported_versions = [0x0304], psk_key_exchange_modes, one key_share entry, and the cookie
only when echoing one; the offered signature schemes contain no MD5/SHA-1/SHA-224 hash
(code points with hash byte ≥ 4) and no DSA (signature byte 2), and the legacy RSASSA-PKCS1-v1_5
schemes (0x0401, 0x0501, 0x0601, for certificate signatures only) come last ("Clients offering
these values MUST list them as the lowest priority", §4.2.3). (By definition; T14 shows the
key share group of a second ClientHello is X25519 or P-256.) -/
theorem T22_client_hello (r sid : ByteArray) (g : Nat) (pub : ByteArray) (host : String)
    (cookie : Option ByteArray) :
    clientHelloBody r sid (g, pub) host cookie =
      be16 0x0303 ++ r ++ vec8 sid ++ vec16 (be16 TLS_CHACHA20_POLY1305_SHA256) ++ vec8 (u8 0) ++
      vec16 (concatAll [
        ext 0 (vec16 (u8 0 ++ vec16 (ofString host))),
        ext 10 (vec16 (be16 GROUP_X25519 ++ be16 GROUP_SECP256R1)),
        ext 13 (vec16 (concatAll (sigAlgs.map be16))),
        ext 16 (vec16 (vec8 (ofString "http/1.1"))),
        ext 43 (vec8 (be16 0x0304)),
        ext 45 (vec8 (u8 1)),
        ext 51 (vec16 (be16 g ++ vec16 pub))] ++
        (match cookie with | some c => ext 44 c | none => ByteArray.empty)) ∧
    (∀ s ∈ sigAlgs, 4 ≤ s / 256 ∧ s % 256 ≠ 2) ∧
    sigAlgs = [0x0403, 0x0503, 0x0804, 0x0805, 0x0806, 0x0401, 0x0501, 0x0601] :=
  ⟨rfl, by decide, rfl⟩

/-! ## Server (RFC 8446 §4.1.1, §4.1.2, §4.2, §9.2) -/

theorem negotiate_accept' (ch : ClientHello) (scheme g : Nat) (k : ByteArray) (sc : Nat)
    (alpn : Bool) (h : negotiate ch scheme = .accept g k sc alpn) :
    0x0304 ∈ ch.versions ∧ TLS_CHACHA20_POLY1305_SHA256 ∈ ch.suites ∧ scheme ∈ ch.sigAlgs ∧
    sc = scheme ∧ (g, k) ∈ ch.shares ∧
    ((g = GROUP_X25519 ∧ k.size = 32) ∨ (g = GROUP_SECP256R1 ∧ k.size = 65)) ∧
    alpn = ch.alpn.contains http11 := by
  unfold negotiate at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  rename_i h3
  split at h; · cases h
  have h1 : 0x0304 ∈ ch.versions := by simpa using h1
  have h2 : TLS_CHACHA20_POLY1305_SHA256 ∈ ch.suites := by simpa using h2
  have h3 : scheme ∈ ch.sigAlgs := by simpa using h3
  split at h
  · rename_i a k' hf
    cases h
    have hm := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact ⟨h1, h2, h3, rfl, by rw [← hp.1]; exact hm, Or.inl ⟨rfl, hp.2⟩, rfl⟩
  · split at h
    · rename_i a k' hf
      cases h
      have hm := List.mem_of_find?_eq_some hf
      have hp := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at hp
      exact ⟨h1, h2, h3, rfl, by rw [← hp.1]; exact hm, Or.inr ⟨rfl, hp.2⟩, rfl⟩
    · cases h

theorem checkClientHello_none (ch : ClientHello) (h : checkClientHello ch = none)
    (hv : 0x0304 ∈ ch.versions) :
    0x0300 < ch.legacyVersion ∧ ch.compression.toList = [0] ∧ ch.extTypes.Nodup ∧
    13 ∈ ch.extTypes ∧ (41 ∈ ch.extTypes ∨ 10 ∈ ch.extTypes) ∧
    (10 ∈ ch.extTypes ↔ 51 ∈ ch.extTypes) ∧ ∀ s ∈ ch.shares, s.1 ∈ ch.groups := by
  unfold checkClientHello at h
  split at h; · cases h
  rename_i h1
  split at h
  · rename_i h2; simp [hv] at h2
  split at h; · cases h
  rename_i h3
  split at h; · cases h
  rename_i h4
  split at h; · cases h
  rename_i h5
  split at h; · cases h
  rename_i h6
  split at h; · cases h
  rename_i h7
  split at h; · cases h
  rename_i h7b
  split at h; · cases h
  rename_i h8
  refine ⟨by omega, by simpa using h3, by simpa using h4, by simpa using h5, ?_, ?_, ?_⟩
  · by_cases h41 : 41 ∈ ch.extTypes
    · exact Or.inl h41
    · right; simpa [h41] using h6
  · have := h7; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this
    simpa using this
  · intro s hs
    have := h8
    simp only [List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_exists, not_and] at this
    have := this s hs
    simpa using this

/-- **T23 — what the server accepts (§4.1.1, §4.1.2, §4.2, §4.2.1, §4.2.3, §4.2.8, §4.4.3,
§9.2, Appendix D.5).**
"If the server selects an (EC)DHE group ... the server's share MUST be in the same group as one
of the client's shares." "If there is no overlap between the received "supported_groups" and the
groups supported by the server, then the server MUST abort the handshake." "If a TLS 1.3
ClientHello is received with any other value in this field [compression], the server MUST abort
the handshake with an "illegal_parameter" alert." "servers MUST NOT use the
ClientHello.legacy_version value for version negotiation and MUST use only the
"supported_versions" extension to determine client preferences." "Servers MUST only select a
version of TLS present in that extension." "If a server is authenticating via a certificate and
the client has not sent a "signature_algorithms" extension, then the server MUST abort the
handshake with a "missing_extension" alert." "Servers MUST NOT send a KeyShareEntry for any group
not indicated in the client's "supported_groups" extension." "If the CertificateVerify message is
sent by a server, the signature algorithm MUST be one offered in the client's
"signature_algorithms" extension." "Servers receiving a ClientHello which does not conform to
these requirements MUST abort the handshake with a "missing_extension" alert." "Implementations
MUST NOT send extension responses if the remote endpoint did not send the corresponding extension
requests."

Proved: when `serverChoice` (called by `Server.accept` on the parsed ClientHello; every `alert`
is sent and the handshake fails) accepts, the client offered TLS 1.3 in supported_versions, our
cipher suite and the certificate's signature scheme (which the server then signs with, T24), the
chosen key share is one the client sent, of the right size, for X25519 or P-256 and for a group in
its supported_groups; legacy_version was above 0x0300; compression was exactly `[0]`; no
extension type was repeated; signature_algorithms was present; supported_groups and key_share
were either both present or both absent (and supported_groups present unless pre_shared_key
was); and the server answers with ALPN exactly when the client offered http/1.1. -/
theorem T23_server_accepts (ch : ClientHello) (scheme g : Nat) (k : ByteArray) (sc : Nat)
    (alpn : Bool) (h : serverChoice ch scheme = .accept g k sc alpn) :
    0x0304 ∈ ch.versions ∧ TLS_CHACHA20_POLY1305_SHA256 ∈ ch.suites ∧ scheme ∈ ch.sigAlgs ∧
    sc = scheme ∧ (g, k) ∈ ch.shares ∧ g ∈ ch.groups ∧
    ((g = GROUP_X25519 ∧ k.size = 32) ∨ (g = GROUP_SECP256R1 ∧ k.size = 65)) ∧
    0x0300 < ch.legacyVersion ∧ ch.compression.toList = [0] ∧ ch.extTypes.Nodup ∧
    13 ∈ ch.extTypes ∧ (41 ∈ ch.extTypes ∨ 10 ∈ ch.extTypes) ∧
    (10 ∈ ch.extTypes ↔ 51 ∈ ch.extTypes) ∧
    alpn = ch.alpn.contains http11 := by
  unfold serverChoice at h
  split at h
  · cases h
  · rename_i hc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := negotiate_accept' ch scheme g k sc alpn h
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := checkClientHello_none ch hc h1
    exact ⟨h1, h2, h3, h4, h5, c7 _ h5, h6, c1, c2, c3, c4, c5, c6, h7⟩

theorem privKey_scheme (k : Sign.PrivKey) : k.scheme = 0x0403 ∨ k.scheme = 0x0804 := by
  cases k <;> simp [Sign.PrivKey.scheme]

/-- **T24 — the server's flight (§4.3.1, §4.4.1–§4.4.4, §4.2.3).**
"In all handshakes, the server MUST send the EncryptedExtensions message immediately after the
ServerHello message." "The server MUST send a Certificate message whenever the agreed-upon key
exchange method uses certificates for authentication." "Servers MUST send this message
[CertificateVerify] when authenticating via a certificate." "When sent, this message MUST appear
immediately after the Certificate message and immediately prior to the Finished message." "If the
CertificateVerify message is sent by a server, the signature algorithm MUST be one offered in the
client's "signature_algorithms" extension." "RSA signatures MUST use an RSASSA-PSS algorithm".
"The SHA-1 algorithm MUST NOT be used in any signatures of CertificateVerify messages."

Proved: `serverFlight` (which `Server.accept` encrypts and sends right after ServerHello and the
compatibility CCS) is exactly EncryptedExtensions ‖ Certificate ‖ CertificateVerify ‖ Finished;
the CertificateVerify signs `certVerifyContent` (T17) of the hash of the transcript through
Certificate with the identity key's scheme (`serverFlight` refuses any other), which is
`ecdsa_secp256r1_sha256` or `rsa_pss_rsae_sha256` (never PKCS#1 v1.5 or SHA-1); by T23 that scheme was offered by the client
(`Server.accept` passes `ident.key.scheme` to `serverChoice`); the Finished is
`finishedVerify` (T11) over the transcript through CertificateVerify; and the returned
transcript (used for the application secrets and the client Finished check) ends with it.
(That the Certificate list is non-empty is `Identity.ofPem`'s job: see `identity_ofPem_matches`.) -/
theorem T24_server_flight (secrets : HsSecrets) (t : ByteArray) (chain : List ByteArray)
    (key : Sign.PrivKey) (alpn : Bool) (salt flight t' : ByteArray)
    (h : serverFlight secrets t chain key alpn salt = some (flight, t')) :
    ∃ sc sig,
      Sign.certVerify key (SHA256.hash (t ++ encryptedExtensions alpn ++ certificateMsg chain))
        salt = some (sc, sig) ∧
      sc = key.scheme ∧ (sc = 0x0403 ∨ sc = 0x0804) ∧
      flight = encryptedExtensions alpn ++ certificateMsg chain ++ certVerifyMsg sc sig ++
        finishedMsg secrets.serverHs
          (t ++ encryptedExtensions alpn ++ certificateMsg chain ++ certVerifyMsg sc sig) ∧
      t' = t ++ encryptedExtensions alpn ++ certificateMsg chain ++ certVerifyMsg sc sig ++
        finishedMsg secrets.serverHs
          (t ++ encryptedExtensions alpn ++ certificateMsg chain ++ certVerifyMsg sc sig) := by
  unfold serverFlight at h
  cases hc : Sign.certVerify key
      (SHA256.hash (t ++ encryptedExtensions alpn ++ certificateMsg chain)) salt with
  | none => simp [hc] at h
  | some p =>
    obtain ⟨sc, sig⟩ := p
    by_cases hs : sc = key.scheme
    · simp only [hc, hs, Option.bind_some, bind, ne_eq, not_true_eq_false, ↓reduceIte,
        Option.some.injEq, Prod.mk.injEq, pure] at h
      obtain ⟨rfl, rfl⟩ := h
      subst hs
      exact ⟨_, sig, rfl, rfl, privKey_scheme key, rfl, rfl⟩
    · simp [hc, hs, bind] at h

/-- **T25 — ServerHello and EncryptedExtensions as sent (§4.1.3, §4.2, §4.2.1, App. D.4).**
"the legacy_version field MUST be set to 0x0303"; "legacy_compression_method: A single byte which
MUST have the value 0"; "The ServerHello MUST only include extensions which are required to
establish the cryptographic context and negotiate the protocol version. All TLS 1.3 ServerHello
messages MUST contain the "supported_versions" extension."; "A server which negotiates TLS 1.3
MUST respond by sending a "supported_versions" extension containing the selected version value
(0x0304). It MUST set the ServerHello.legacy_version field to 0x0303 (TLS 1.2)."

Proved (by definition): `serverHello` (sent by `Server.accept` with the client's session id,
`ch.sessionId`, as the echo) is legacy_version 0x0303 ‖ random ‖ the echoed session id ‖
TLS_CHACHA20_POLY1305_SHA256 ‖ compression 0 ‖ exactly two extensions, supported_versions =
0x0304 and key_share; EncryptedExtensions carries only ALPN = http/1.1 and only when `alpn`
(which by T23 means the client offered http/1.1), otherwise nothing. -/
theorem T25_server_hello (r sid : ByteArray) (g : Nat) (pub : ByteArray) (alpn : Bool) :
    serverHello r sid g pub =
      Record.hsMsg 2 (be16 0x0303 ++ r ++ vec8 sid ++ be16 TLS_CHACHA20_POLY1305_SHA256 ++ u8 0 ++
        vec16 (ext 43 (be16 0x0304) ++ ext 51 (be16 g ++ vec16 pub))) ∧
    encryptedExtensions alpn =
      Record.hsMsg 8 (vec16 (if alpn then ext 16 (vec16 (vec8 http11)) else ByteArray.empty)) :=
  ⟨rfl, rfl⟩

/-- **T26 — the server's message order (§4, §4.4.4, §5.1, Appendix A.2).**
"A peer which receives a handshake message in an unexpected order MUST abort the handshake with an
"unexpected_message" alert." "Recipients of Finished messages MUST verify that the contents are
correct and if incorrect MUST terminate the connection with a "decrypt_error" alert."
"Implementations MUST verify that all messages immediately preceding a key change align with a
record boundary; if not, then they MUST terminate the connection with an "unexpected_message"
alert."

Proved: `checkFirstMessage` (called by `Server.accept` on the first handshake message) accepts
only a ClientHello that ends its record, and `checkClientFinished` (called on the next handshake
message; the server never asks for a client certificate, so the RFC sequence is just Finished)
accepts only a Finished equal to `finishedVerify clientHs transcript` that ends its record;
anything else is `unexpected_message` (10) or, for a wrong Finished, `decrypt_error` (51). The
connection object is created only after both accepted. -/
theorem T26_server_order (clientHs transcript : ByteArray) (ty : Nat) (body rest : ByteArray) :
    (Server.checkFirstMessage ty rest = none ↔ ty = 1 ∧ rest.size = 0) ∧
    (Server.checkClientFinished clientHs transcript ty body rest = none ↔
      ty = 20 ∧ body = finishedVerify clientHs transcript ∧ rest.size = 0) ∧
    (ty ≠ 20 → Server.checkClientFinished clientHs transcript ty body rest = some 10) ∧
    (ty = 20 → body ≠ finishedVerify clientHs transcript →
      Server.checkClientFinished clientHs transcript ty body rest = some 51) := by
  have hf := (T16_finished clientHs transcript body)
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold Server.checkFirstMessage
    by_cases h1 : ty = 1 <;> by_cases h2 : rest.size = 0 <;> simp [h1, h2]
  · unfold Server.checkClientFinished
    by_cases h1 : ty = 20
    · simp only [h1, ne_eq, not_true_eq_false, ↓reduceIte, true_and]
      rcases hf.2 with hn | hs
      · rw [hn]; have := hf.1.mp hn
        simp only [finishedVerify] at this ⊢
        by_cases h2 : rest.size = 0 <;> simp [h2, this]
      · rw [hs]
        constructor
        · intro h; cases h
        · intro ⟨hb, _⟩
          have := hf.1.mpr (by simpa [finishedVerify] using hb)
          rw [this] at hs; cases hs
    · simp [h1]
  · intro h1; simp [Server.checkClientFinished, h1]
  · intro h1 hb
    subst h1
    have : checkFinished clientHs transcript body = some 51 := by
      rcases hf.2 with hn | hs
      · exact absurd (by simpa [finishedVerify] using hf.1.mp hn) hb
      · exact hs
    simp [Server.checkClientFinished, this]

/-- **T23b — the server's refusals (§4.1.2, §4.2.1, §4.2.3, §4.2.9, §9.2, Appendix D.2, D.5).**
"Servers MUST be prepared to receive ClientHellos that include this extension but do not include
0x0304 in the list of versions." "If the "supported_versions" extension is absent and the server
only supports versions greater than ClientHello.legacy_version, the server MUST abort the
handshake with a "protocol_version" alert." "Any endpoint receiving a Hello message with
ClientHello.legacy_version ... set to 0x0300 MUST abort the handshake with a "protocol_version"
alert." "If a TLS 1.3 ClientHello is received with any other value in this field, the server
MUST abort the handshake with an "illegal_parameter" alert." "If a server is authenticating via a
certificate and the client has not sent a "signature_algorithms" extension, then the server MUST
abort the handshake with a "missing_extension" alert." "If clients offer "pre_shared_key" without
a "psk_key_exchange_modes" extension, servers MUST abort the handshake."

Proved for `serverChoice` (called by `Server.accept`, which sends the alert and fails). -/
theorem T23b_server_refuses (ch : ClientHello) (scheme : Nat) :
    (ch.legacyVersion ≤ 0x0300 → serverChoice ch scheme = .alert 70) ∧
    (0x0300 < ch.legacyVersion → 0x0304 ∉ ch.versions → serverChoice ch scheme = .alert 70) ∧
    (0x0300 < ch.legacyVersion → 0x0304 ∈ ch.versions → ch.compression.toList ≠ [0] →
      serverChoice ch scheme = .alert 47) ∧
    (0x0300 < ch.legacyVersion → 0x0304 ∈ ch.versions → ch.compression.toList = [0] →
      ch.extTypes.Nodup → 13 ∉ ch.extTypes → serverChoice ch scheme = .alert 109) ∧
    (checkClientHello ch = none → 41 ∈ ch.extTypes → 0x0304 ∈ ch.versions →
      45 ∈ ch.extTypes) := by
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 h4 h5 => ?_, ?_⟩
  · simp [serverChoice, checkClientHello, h]
  · have : checkClientHello ch = none := by
      simp [checkClientHello, show ¬ ch.legacyVersion ≤ 0x0300 by omega, h2]
    simp only [serverChoice, this]
    unfold negotiate; simp [h2]
  · simp [serverChoice, checkClientHello, show ¬ ch.legacyVersion ≤ 0x0300 by omega, h2, h3]
  · simp [serverChoice, checkClientHello, show ¬ ch.legacyVersion ≤ 0x0300 by omega, h2, h3, h4,
      h5]
  · intro h h41 _
    by_cases h45 : 45 ∈ ch.extTypes
    · exact h45
    exfalso
    revert h
    unfold checkClientHello
    repeat' split
    all_goals simp_all

/-- **T23c — the server's alerts (§2.1, §4.1.1, §6).**
"If there is no overlap between the received "supported_groups" and the groups supported by the
server, then the server MUST abort the handshake with a "handshake_failure" or an
"insufficient_security" alert." "If the server is unable to negotiate a supported set of
parameters ..., it MUST abort the handshake with either a "handshake_failure" or
"insufficient_security" fatal alert."

Proved: `serverChoice` only ever answers with one of protocol_version (70), illegal_parameter
(47), missing_extension (109), handshake_failure (40) or no_application_protocol (120); and a
well-formed TLS 1.3 ClientHello whose key shares are all for groups other than X25519 and P-256
gets handshake_failure (40) — LeanTLS does not send a HelloRetryRequest (§4.1.1 says it MUST when
supported_groups overlaps but key_share does not; see the CSV, not implemented). -/
theorem T23c_server_alerts (ch : ClientHello) (scheme a : Nat)
    (h : serverChoice ch scheme = .alert a) : a ∈ [70, 47, 109, 40, 120] := by
  have hc : ∀ b, checkClientHello ch = some b → b ∈ [70, 47, 109] := by
    intro b hb
    revert hb
    unfold checkClientHello
    repeat' split
    all_goals (intro hb; cases hb; try simp)
  have hn : negotiate ch scheme = .alert a → a ∈ [70, 40, 120] := by
    unfold negotiate
    repeat' split
    all_goals (intro hb; cases hb; try simp)
  unfold serverChoice at h
  split at h
  · rename_i b hb
    cases h
    have := hc a hb
    simp at this ⊢; omega
  · have := hn h
    simp at this ⊢; omega

theorem T23c_no_share (ch : ClientHello) (scheme : Nat) (hc : checkClientHello ch = none)
    (hv : 0x0304 ∈ ch.versions) (hs : TLS_CHACHA20_POLY1305_SHA256 ∈ ch.suites)
    (hsig : scheme ∈ ch.sigAlgs) (halpn : ch.alpn = [] ∨ http11 ∈ ch.alpn)
    (hno : ∀ s ∈ ch.shares, s.1 ≠ GROUP_X25519 ∧ s.1 ≠ GROUP_SECP256R1) :
    serverChoice ch scheme = .alert 40 := by
  have h1 : ch.shares.find? (fun (g, k) => g == GROUP_X25519 && k.size == 32) = none := by
    rw [List.find?_eq_none]
    intro ⟨g, k⟩ hm
    have := (hno _ hm).1
    simp_all
  have h2 : ch.shares.find? (fun (g, k) => g == GROUP_SECP256R1 && k.size == 65) = none := by
    rw [List.find?_eq_none]
    intro ⟨g, k⟩ hm
    have := (hno _ hm).2
    simp_all
  have ha : (!ch.alpn.isEmpty && !ch.alpn.contains http11) = false := by
    rcases halpn with h | h <;> simp [h]
  simp only [serverChoice, hc, negotiate]
  have hv' : ch.versions.contains 0x0304 = true := by simpa using hv
  have hs' : ch.suites.contains TLS_CHACHA20_POLY1305_SHA256 = true := by simpa using hs
  have hsig' : ch.sigAlgs.contains scheme = true := by simpa using hsig
  rw [hv', hs', hsig', ha, h1, h2]
  rfl

end LeanTLS.Requirements
