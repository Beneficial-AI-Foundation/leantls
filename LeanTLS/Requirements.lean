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

end LeanTLS.Requirements
