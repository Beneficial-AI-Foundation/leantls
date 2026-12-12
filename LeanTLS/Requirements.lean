import LeanTLS.Client
import LeanTLS.Server
import LeanTLS.Spec.IOHandshake
import LeanTLS.Spec.X509Parse
import LeanTLS.Spec.AESGCM

import LeanTLS.Spec.SHA2Props
import LeanTLS.Spec.SigSound
import LeanTLS.Spec.PemProps
import LeanTLS.Spec.PrivKeyProps
/-!
# RFC 9846 requirements as theorems

Each `T<n>` below quotes one or more MUST-level sentences of RFC 9846 (TLS 1.3) and proves, for
all inputs, a statement about the functions the client (`LeanTLS.connect`, `Conn.*`) and the
server (`Server.accept`, `Server.Conn.*`) actually call. Where the decision sits inside IO code,
it was extracted into a pure function in the same module (`Client.lean`, `Server.lean`,
`ServerMessages.lean`), the IO code calls it, and the docstring says where.

What this is and is not:
* It is our reading of the RFC sentences, stated in Lean and proved. It is not a proof against an
  independent formalisation of TLS 1.3, and it says nothing about the cryptographic strength of
  the primitives.
* The connection logic is one program per operation (`clientConnect`, `serverAccept`, `writeOp`,
  `readOp`, `keyUpdateOp`, `closeOp`, Client.lean) over an effect interface; the binaries run it
  with socket effects through the one interpreter `Prog.interp`, and the pure model `Model.run`
  (Spec/IOModel.lean) is the same interpreter with pure effects (`Model.run_eq_interp`). T28–T34
  are about whole connections in that model. Trusted: the socket and transport effects, the
  clock, `IO.Ref`, and `IO.getRandomBytes` (README).
* `docs/rfc9846-musts.csv` maps every MUST/SHALL/REQUIRED sentence of RFC 9846 to a requirement
  here, or says why it is not applicable, or that it is implemented but not proved, or missing
  (`docs/rfc8446-musts.csv` is the earlier RFC 8446 table). `docs/requirements-index.md` lists
  T1–T105 with file and topic (T42–T48 are in `Requirements/Srv.lean`, T69–T75 in
  `Requirements/Engine.lean`, T76–T79, T84, T85 in `Requirements/Prim.lean`, the side-channel
  requirements T86–T92 in `Requirements/CT.lean`, T93–T105 in `Requirements/Rfc9846.lean`).

All proofs are kernel-checked; no `native_decide`, no `sorry`, no new axioms.
-/
namespace LeanTLS.Requirements
open LeanTLS TLS13 Record

/-! ## Record layer (RFC 9846 §5) -/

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
application keys and, through `Dir.next`, after every KeyUpdate, in `clientKeys`, `serverFinish`
and `onKeyUpdate`) has sequence number 0 and a 12-byte IV, whatever the key length (16 for
TLS_AES_128_GCM_SHA256, 32 for TLS_CHACHA20_POLY1305_SHA256). -/
theorem T2_ofSecret (sec : ByteArray) (keyLen : Nat) :
    (Dir.ofSecret sec keyLen).seq = 0 ∧ (Dir.ofSecret sec keyLen).keys.iv.size = 12 := by
  refine ⟨rfl, ?_⟩
  simp [Dir.ofSecret, trafficKeys]

/-- **T2b — one sequence number per record, no wrap (§5.3).**
"If a TLS implementation would need to wrap a sequence number, it MUST either rekey (Section
4.6.3) or terminate the connection."

Proved: `Dir.seal` (every protected record either side sends goes through it: `Dir.sealAll`
for writes and the server's handshake flight, `alertRecord` for alerts, the client's Finished)
protects with the current sequence number, which is below the key usage limit `keyRecordLimit`
(2^24, RFC 9846 §5.5; far below 2^64), and the next direction has the same keys and sequence
number + 1; it refuses (`none`, the callers then fail the connection) exactly when the sequence
number has reached that limit. -/
theorem T2_seal (d : Dir) (ty : UInt8) (c r : ByteArray) (d' : Dir)
    (h : d.seal ty c = some (r, d')) :
    d.seq < keyRecordLimit ∧ r = sealRecord d.keys.key d.keys.iv d.seq ty c ∧
    d'.seq = d.seq + 1 ∧ d'.keys = d.keys ∧ d'.secret = d.secret := by
  unfold Dir.seal at h
  split at h
  · rename_i hlt
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hlt, rfl, rfl, rfl, rfl⟩
  · cases h

theorem T2_seal_none (d : Dir) (ty : UInt8) (c : ByteArray) :
    d.seal ty c = none ↔ keyRecordLimit ≤ d.seq := by
  unfold Dir.seal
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

/-- `Dir.seal` applied to a list of records in turn (what `Dir.sealAll` does, one record at a
time). -/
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
    ∀ i (hi : i < ms.length), d.seq + i < keyRecordLimit ∧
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

theorem sealRun_append : ∀ (ms1 ms2 : List (UInt8 × ByteArray)) (d d1 d2 : Dir)
    (rs1 rs2 : List ByteArray), sealRun d ms1 = some (rs1, d1) → sealRun d1 ms2 = some (rs2, d2) →
    sealRun d (ms1 ++ ms2) = some (rs1 ++ rs2, d2)
  | [], ms2, d, d1, d2, rs1, rs2, h1, h2 => by
    simp only [sealRun, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    simpa using h2
  | (ty, c) :: ms1, ms2, d, d1, d2, rs1, rs2, h1, h2 => by
    simp only [sealRun] at h1
    split at h1
    · cases h1
    · rename_i r d0 hs
      split at h1
      · cases h1
      · rename_i rs0 d3 h3
        simp only [Option.some.injEq, Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl⟩ := h1
        have := sealRun_append ms1 ms2 d0 d3 d2 rs0 rs2 h3 h2
        simp [sealRun, hs, this]

theorem sealAll_go_spec (ty : UInt8) (data : ByteArray) : ∀ (fuel off : Nat) (d : Dir)
    (acc out : ByteArray) (d' : Dir), Dir.sealAll.go ty data fuel off d acc = some (out, d') →
    ∃ (cs rs : List ByteArray), sealRun d (cs.map (ty, ·)) = some (rs, d') ∧
      out = rs.foldl (· ++ ·) acc ∧ ∀ c ∈ cs, c.size ≤ 16384
  | 0, off, d, acc, out, d', h => by
    simp only [Dir.sealAll.go, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], [], rfl, rfl, by simp⟩
  | fuel + 1, off, d, acc, out, d', h => by
    have hsz : (data.extract off (off + min 16384 (data.size - off))).size ≤ 16384 := by
      simp only [ByteArray.size_extract]; omega
    simp only [Dir.sealAll.go] at h
    split at h
    · cases h
    · rename_i r d1 hs
      split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        refine ⟨[data.extract off (off + min 16384 (data.size - off))], [r], ?_, rfl, ?_⟩
        · simp [sealRun, hs]
        · intro c hc; simp only [List.mem_singleton] at hc; subst hc; exact hsz
      · obtain ⟨cs, rs, h1, h2, h3⟩ := sealAll_go_spec ty data fuel _ d1 _ out d' h
        refine ⟨data.extract off (off + min 16384 (data.size - off)) :: cs, r :: rs, ?_, h2, ?_⟩
        · simp [sealRun, hs, h1]
        · intro c hc
          simp only [List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact hsz
          · exact h3 c hc

/-- **`Dir.sealAll` is `Dir.seal`, record by record** (so T2_seal, `sealRun_spec` and
T2_no_nonce_reuse apply to it): its output is the concatenation of the records `sealRun`
produces for chunks of at most 2^14 bytes, and the direction it returns is the one after them.
`Dir.sealAll` seals every write of both `Conn`s (`Dir.sendStep`) and the server's handshake
flight (`Server.accept`). -/
theorem sealAll_spec (d : Dir) (ty : UInt8) (data out : ByteArray) (d' : Dir)
    (h : d.sealAll ty data = some (out, d')) :
    ∃ (cs rs : List ByteArray), sealRun d (cs.map (ty, ·)) = some (rs, d') ∧ out = concatAll rs ∧
      ∀ c ∈ cs, c.size ≤ 2 ^ 14 := by
  obtain ⟨cs, rs, h1, h2, h3⟩ := sealAll_go_spec ty data _ _ d _ out d' h
  exact ⟨cs, rs, h1, h2, fun c hc => by have := h3 c hc; simpa using this⟩

/-- Successive writes on one connection, each through `Dir.sendStep` with the direction the
previous one returned (what the engine does: `sendSealed` and `closeOp` store the direction
`Dir.sendStep` returns before sending; `T31_seal_inv` proves it for whole connections). The result is the bytes each write
sends. -/
def writeRun (d : Dir) : List (UInt8 × ByteArray) → Option (List ByteArray × Dir)
  | [] => some ([], d)
  | (ty, data) :: ws =>
    match Dir.sendStep ty data d with
    | (none, _) => none
    | (some out, d') => (writeRun d' ws).map fun (outs, d'') => (out :: outs, d'')

theorem sendStep_some (ty : UInt8) (data out : ByteArray) (d d' : Dir)
    (h : Dir.sendStep ty data d = (some out, d')) : d.sealAll ty data = some (out, d') := by
  unfold Dir.sendStep at h
  split at h
  · rename_i o d0 hs
    simp only [Prod.mk.injEq, Option.some.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact hs
  · simp at h

theorem writeRun_sealRun : ∀ (ws : List (UInt8 × ByteArray)) (d : Dir) (outs : List ByteArray)
    (d' : Dir), writeRun d ws = some (outs, d') →
    ∃ (rss : List (List ByteArray)) (ms : List (UInt8 × ByteArray)),
      sealRun d ms = some (rss.flatten, d') ∧ outs = rss.map concatAll ∧ ∀ m ∈ ms, m.2.size ≤ 2 ^ 14
  | [], d, outs, d', h => by
    simp only [writeRun, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], [], rfl, rfl, by simp⟩
  | (ty, data) :: ws, d, outs, d', h => by
    simp only [writeRun] at h
    cases hst : Dir.sendStep ty data d with
    | mk o d1 =>
      rw [hst] at h
      cases o with
      | none => cases h
      | some out =>
        simp only at h
        cases hw : writeRun d1 ws with
        | none => rw [hw] at h; cases h
        | some p =>
          obtain ⟨outs1, d2⟩ := p
          rw [hw] at h
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨cs, rs, h1, h2, h3⟩ := sealAll_spec d ty data out d1 (sendStep_some _ _ _ _ _ hst)
          obtain ⟨rss, ms, h4, h5, h6⟩ := writeRun_sealRun ws d1 outs1 d2 hw
          refine ⟨rs :: rss, cs.map (ty, ·) ++ ms, ?_, ?_, ?_⟩
          · simpa using sealRun_append _ _ _ _ _ _ _ h1 h4
          · simp [h2, h5]
          · intro m hm
            simp only [List.mem_append, List.mem_map] at hm
            rcases hm with ⟨c, hc, rfl⟩ | hm
            · exact h3 c hc
            · exact h6 m hm

/-- **T2e — consecutive records written on a connection use strictly increasing sequence
numbers (§5.3).** For any sequence of writes on a connection whose sending direction starts as
`d` (each write through `Dir.sendStep`, the direction it returns kept for the next one, see
`writeRun`), the bytes of the writes are the records of one `sealRun`: record `i` of the whole
sequence is sealed with sequence number `d.seq + i` (below `keyRecordLimit` = 2^24, RFC 9846
§5.5, so below 2^64) and content of at most 2^14
bytes, and the direction afterwards has sequence number `d.seq` + the number of records. So
no two records of a connection's direction share a sequence number, hence (T1, `d` from
`Dir.ofSecret`: T2_no_nonce_reuse) a nonce. -/
theorem T2_writes (d : Dir) (ws : List (UInt8 × ByteArray)) (outs : List ByteArray) (d' : Dir)
    (h : writeRun d ws = some (outs, d')) :
    ∃ (rss : List (List ByteArray)) (ms : List (UInt8 × ByteArray)),
      outs = rss.map concatAll ∧ rss.flatten.length = ms.length ∧ d'.seq = d.seq + ms.length ∧
      ∀ i (hi : i < ms.length), d.seq + i < keyRecordLimit ∧ ms[i].2.size ≤ 2 ^ 14 ∧
        rss.flatten[i]? = some (sealRecord d.keys.key d.keys.iv (d.seq + i) ms[i].1 ms[i].2) := by
  obtain ⟨rss, ms, h1, h2, h3⟩ := writeRun_sealRun ws d outs d' h
  obtain ⟨hl, hs, _, hall⟩ := sealRun_spec ms d _ d' h1
  refine ⟨rss, ms, h2, hl, hs, fun i hi => ?_⟩
  obtain ⟨a, b⟩ := hall i hi
  exact ⟨a, h3 _ (List.getElem_mem hi), b⟩

/-- **T2d — no nonce reuse within a direction (§5.3, combining T1 and T2).**
Proved: when a direction made by `Dir.ofSecret` protects a sequence of records with `Dir.seal`,
record `i` uses sequence number `i` (all below 2^64), and any two different records of the
sequence use different nonces under the same key. -/
theorem T2_no_nonce_reuse (sec : ByteArray) (keyLen : Nat) (ms : List (UInt8 × ByteArray))
    (rs : List ByteArray) (d' : Dir) (h : sealRun (Dir.ofSecret sec keyLen) ms = some (rs, d'))
    (i j : Nat) (hi : i < ms.length) (hj : j < ms.length) (hij : i ≠ j) :
    rs[i]? = some (sealRecord (Dir.ofSecret sec keyLen).keys.key (Dir.ofSecret sec keyLen).keys.iv
      i ms[i].1 ms[i].2) ∧
    nonce (Dir.ofSecret sec keyLen).keys.iv i ≠ nonce (Dir.ofSecret sec keyLen).keys.iv j := by
  obtain ⟨_, _, _, hall⟩ := sealRun_spec ms _ rs d' h
  obtain ⟨hi1, hi2⟩ := hall i hi
  obtain ⟨hj1, _⟩ := hall j hj
  have h0 := (T2_ofSecret sec keyLen)
  rw [h0.1, Nat.zero_add] at hi1 hi2 hj1
  have hL : keyRecordLimit < 2 ^ 64 := by decide
  exact ⟨hi2, fun e => hij (nonce_injective _ h0.2 i j (Nat.lt_trans hi1 hL) (Nat.lt_trans hj1 hL) e)⟩

/-- **T3 — record length limits (§5.1, §5.2).**
"The length MUST NOT exceed 2^14 bytes. An endpoint that receives a record that exceeds this
length MUST terminate the connection with a "record_overflow" alert." (TLSPlaintext)
"An endpoint that receives a record from its peer with TLSCiphertext.length larger than
2^14 + 256 octets MUST terminate the connection with a "record_overflow" alert."

Proved: `checkRecordLen` (called on every received record header by `takeRecord` in the engine's `readRecord`, which both
sides use; the callers then fail the connection) accepts exactly the lengths up to 2^14 + 256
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
tag check as real byte equality (the full 16-byte tag over the received header as additional
data and the ciphertext: GHASH-based for AES-128-GCM, Poly1305 for ChaCha20-Poly1305), and is the
decryption (`AEAD.crypt`) of that ciphertext. -/
theorem T4_bad_record_mac (key iv : ByteArray) (seq : Nat) (hdr body : ByteArray)
    (h : AEAD.openMsg key (nonce iv seq) hdr body = none) :
    openChecked key iv seq hdr body = .error 20 :=
  openChecked_badMac key iv seq hdr body h

theorem T4_released_only_if_authentic (key iv : ByteArray) (seq : Nat) (hdr body c : ByteArray)
    (ty : UInt8) (h : openChecked key iv seq hdr body = .ok (c, ty)) :
    16 ≤ body.size ∧
    body.extract (body.size - 16) body.size =
      AEAD.tag key (nonce iv seq) hdr (body.extract 0 (body.size - 16)) ∧
    parseInner (AEAD.crypt key (nonce iv seq) (body.extract 0 (body.size - 16))) =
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

Proved: `sealRecord` writes the header `23 ‖ 0x0303 ‖ length` with length = content + 1 (type)
+ 16 (tag), authenticates that header, and encrypts `content ‖ type` with no (hence all-zero)
padding; the AEAD adds exactly 16 bytes; with content ≤ 2^14 the length is within 2^14 + 256.
`sealRecord` is what both sides use for every record after the ServerHello, apart from the fixed
middlebox CCS (checked by reading `connect` and `Server.accept`): the server's flight and all
writes through `Dir.sealAll` (`sealAll_spec`), every alert after the keys change through
`alertRecord` (`T7_alert_sealed`), the client Finished through `Dir.seal`. Alerts are plaintext
only before the ServerHello (the client: before it processed one; the server: before it sent
one). -/
theorem T7_record_format (key iv : ByteArray) (seq : Nat) (ty : UInt8) (c : ByteArray)
    (hc : c.size ≤ 2 ^ 14) :
    sealRecord key iv seq ty c =
      (u8 23 ++ be16 0x0303 ++ be16 (c.size + 17)) ++
        AEAD.sealMsg key (nonce iv seq) (u8 23 ++ be16 0x0303 ++ be16 (c.size + 17))
          (c ++ Record.single ty ++ zeros 0) ∧
    (∀ k n a m, (AEAD.sealMsg k n a m).size = m.size + 16) ∧
    c.size + 17 ≤ 2 ^ 14 + 256 :=
  ⟨sealRecord_eq key iv seq ty c, AEAD.sealMsg_size, by omega⟩

/-- **T7b — the alert records sent after the keys change are protected.** `alertRecord (some d)`
(every alert the client sends once it has handshake keys, every alert the server sends once it
sent the ServerHello) is `sealRecord` under `d` with the current sequence number, of the 2-byte
alert body; for user_canceled (90) that record is followed by a sealed close_notify
(`T7_alert_sealed_user_canceled`). -/
theorem T7_alert_sealed (d : Dir) (a : Nat) (r : ByteArray) (p : Option Dir) (ha : a ≠ 90)
    (h : alertRecord (some d) a = some (r, p)) :
    d.seq < keyRecordLimit ∧ r = sealRecord d.keys.key d.keys.iv d.seq 21 (alertBody a) ∧
      ∃ d', p = some d' ∧ d'.seq = d.seq + 1 ∧ d'.keys = d.keys := by
  simp only [alertRecord] at h
  cases hs : d.seal 21 (alertBody a) with
  | none => rw [hs] at h; cases h
  | some q =>
    obtain ⟨r', d'⟩ := q
    rw [hs] at h
    simp only [ha, ite_false, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨hlt, hr, hseq, hk, _⟩ := T2_seal d 21 (alertBody a) r' d' hs
    exact ⟨hlt, hr, d', rfl, hseq, hk⟩

/-- **T7b′ — a sent user_canceled is followed by close_notify** (RFC 9846 §6.1: "This alert MUST
be followed by a "close_notify""). `alertRecord (some d) 90` is user_canceled sealed under `d`
with the current sequence number, then close_notify sealed with the next one. -/
theorem T7_alert_sealed_user_canceled (d : Dir) (r : ByteArray) (p : Option Dir)
    (h : alertRecord (some d) 90 = some (r, p)) :
    d.seq + 1 < keyRecordLimit ∧
    r = sealRecord d.keys.key d.keys.iv d.seq 21 (alertBody 90) ++
      sealRecord d.keys.key d.keys.iv (d.seq + 1) 21 (alertBody 0) ∧
      ∃ d', p = some d' ∧ d'.seq = d.seq + 2 ∧ d'.keys = d.keys := by
  simp only [alertRecord] at h
  cases hs : d.seal 21 (alertBody 90) with
  | none => rw [hs] at h; cases h
  | some q =>
    obtain ⟨r1, d1⟩ := q
    rw [hs] at h
    simp only [ite_true] at h
    obtain ⟨_, hr1, hseq1, hk1, _⟩ := T2_seal d 21 (alertBody 90) r1 d1 hs
    cases hs2 : d1.seal 21 (alertBody 0) with
    | none => rw [hs2] at h; cases h
    | some q2 =>
      obtain ⟨r2, d2⟩ := q2
      rw [hs2] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hlt2, hr2, hseq2, hk2, _⟩ := T2_seal d1 21 (alertBody 0) r2 d2 hs2
      refine ⟨by omega, by rw [hr1, hr2, hseq1, hk1], d2, rfl, by omega, by rw [hk2, hk1]⟩

/-- **T7c — the length of what is sent (§5.1, §5.2).** "The length MUST NOT exceed 2^14 bytes."
(TLSPlaintext) "The length [of TLSCiphertext] MUST NOT exceed 2^14 + 256 bytes."
Proved: every write through `Dir.sealAll` (both `Conn`s' writes, the server's flight) is a
`sealRun` of chunks of at most 2^14 bytes, so (T7_record_format) every record sent has a
plaintext of at most 2^14 bytes and a length field of at most 2^14 + 256. -/
theorem T7_sent_length (d : Dir) (ty : UInt8) (data out : ByteArray) (d' : Dir)
    (h : d.sealAll ty data = some (out, d')) :
    ∃ (cs rs : List ByteArray), sealRun d (cs.map (ty, ·)) = some (rs, d') ∧ out = concatAll rs ∧
      ∀ c ∈ cs, c.size ≤ 2 ^ 14 ∧ c.size + 17 ≤ 2 ^ 14 + 256 := by
  obtain ⟨cs, rs, h1, h2, h3⟩ := sealAll_spec d ty data out d' h
  exact ⟨cs, rs, h1, h2, fun c hc => ⟨h3 c hc, by have := h3 c hc; omega⟩⟩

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

Proved: during the handshake the client and server drop a plaintext CCS only if `checkHsCCS`
allows it: it is exactly the byte 0x01 and no handshake message is partly received
(`readPlainHs`, the flight loop in `connect`, the ClientHello and Finished loops in
`Server.accept` send `unexpected_message` and fail otherwise); after the handshake `readStep`
(every record read by `Conn.read` and `Server.Conn.read`) answers `unexpected_message` (10) to
every record whose outer type is not application_data (23), CCS included, and to any decrypted
record whose inner type is not application data, handshake or alert (a protected CCS
included). -/
theorem T8_ccs (b : ByteArray) : isCompatCCS b = true ↔ b.size = 1 ∧ byteAt b 0 = 1 :=
  isCompatCCS_iff b

theorem T8_hs_ccs (pending : Bool) (b : ByteArray) :
    (checkHsCCS pending b = none ↔ pending = false ∧ b.size = 1 ∧ byteAt b 0 = 1) ∧
    (checkHsCCS pending b = none ∨ checkHsCCS pending b = some 10) := by
  constructor
  · unfold checkHsCCS
    cases pending <;> simp [isCompatCCS_iff]
  · unfold checkHsCCS; split
    · simp
    · split <;> simp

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
* while a handshake message is partly received, every record other than a handshake record
  (application data, an alert, close_notify included) is `unexpected_message` (§5.1);
* `closeNotify` only comes from an authenticated alert record of exactly two bytes whose
  description is 0;
* transport EOF is `truncated`, never end-of-data; `readOutcome` (which both `read`s dispatch on)
  turns it into a failure with `truncationError` and reports end-of-data only for `closeNotify`
  (`T9_read_outcome`). Both `read`s throw `truncationError` on EOF and return end-of-data only after
  close_notify, after which they read nothing more (the `closed` flag). -/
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
        have h2322 : ¬ (23 : UInt8) = 22 := by decide
        cases p
        · simp only [Bool.false_eq_true, false_and, ↓reduceIte, ReadEvent.data.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, rfl, hlt, hoc, hs, hk⟩
        · simp [h2322] at h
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
          not_false_eq_true, and_true, ↓reduceIte] at h
        split at h
        · cases h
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
          · split at h <;> cases h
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

/-- **T9 interleaving (§5.1).** While a handshake message is partly received, a record whose
inner type is not handshake is `unexpected_message`: application data, alerts and close_notify
cannot end or interrupt a fragmented handshake message. -/
theorem T9_no_interleave (d : Dir) (hdr body c : ByteArray) (ity : UInt8) (d' : Dir)
    (h : d.open hdr body = .ok ((c, ity), d')) (h22 : ity ≠ 22) :
    readStep d true (some (23, hdr, body)) = .fatal 10 := by
  simp [readStep, h, h22]

theorem readOutcome_endOfData (e : ReadEvent) : readOutcome e = .endOfData ↔ e = .closeNotify := by
  cases e <;> simp [readOutcome]

/-- **Which alert for which read error.** `readOutcome` asks for an alert exactly for an error
this side detected (`.fatal a` → alert `a`, e.g. `bad_record_mac`, `unexpected_message`,
`record_overflow`), never in answer to the peer's alert or to a transport EOF. -/
theorem readOutcome_alert (e : ReadEvent) (m : String) (al : Option Nat)
    (h : readOutcome e = .fail m al) (a : Nat) : al = some a ↔ e = .fatal a := by
  cases e <;> simp [readOutcome] at h <;> obtain ⟨-, rfl⟩ := h <;> simp

/-- **T9 read outcome.** What `Conn.read` and `Server.Conn.read` actually dispatch on: end-of-data
only after an authenticated close_notify; a transport EOF fails with `truncationError` and no
alert. -/
theorem T9_read_outcome (d : Dir) (p : Bool) (r : Option (Nat × ByteArray × ByteArray)) :
    (readOutcome (readStep d p r) = .endOfData → ∃ hdr body c d', r = some (23, hdr, body) ∧
      d.open hdr body = .ok ((c, 21), d') ∧ c.size = 2 ∧ rd8 c 1 = 0) ∧
    (r = none → readOutcome (readStep d p r) = .fail truncationError none) :=
  ⟨fun h => (T9_read_contract d p r).1 ((readOutcome_endOfData _).1 h), fun h => by subst h; rfl⟩

/-! ## Key schedule (RFC 9846 §7) -/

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

/-- **T11 — the key schedule computes the RFC formulas (§7.1, §7.2, §7.3, §4.5.4).**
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
Finished); after a HelloRetryRequest, ClientHello1 is replaced by `messageHash` (§4.5.1). -/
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

/-! ## Client: ServerHello and HelloRetryRequest (RFC 9846 §4.2.3, §4.2.4, §4.3) -/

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
    (suites : List Nat) (h : checkHelloCommon sid allowed sh suites = none) :
    sh.legacyVersion = 0x0303 ∧ 43 ∈ sh.extTypes ∧ sh.version = 0x0304 ∧ sh.sessionIdEcho = sid ∧
    sh.cipherSuite ∈ suites ∧ sh.compression = 0 ∧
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
              split at h
              · cases h
              · rename_i h7
                exact ⟨by simpa using h3, by simpa using h2, by simpa using h4, by simpa using h5,
                  by simpa using h6, by simpa using h7, h⟩

/-- **T12 — the client accepts a ServerHello only if (§4.2.3, §4.2.4, §4.3, §4.3.1, §4.3.8,
Appendix E.5):**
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
not a HelloRetryRequest, with legacy_version 0x0303 (RFC 9846 §4.2.3), a supported_versions extension
selecting 0x0304, our session id echoed, a cipher suite we offered (`suites`; `connect` passes
the list it sent in the ClientHello), compression 0, no duplicate
extension and no extension other than supported_versions and key_share, a key share for the group
of the share we sent (after a HelloRetryRequest: the group it asked for), and — after a
HelloRetryRequest — the same cipher suite as the HelloRetryRequest. -/
theorem T12_serverHello_accepted (sid : ByteArray) (g : Nat) (hrr : Option ServerHello)
    (sh : ServerHello) (suites : List Nat) (h : helloStep sid g hrr sh suites = .proceed) :
    sh.isHRR = false ∧ sh.legacyVersion = 0x0303 ∧ 43 ∈ sh.extTypes ∧ sh.version = 0x0304 ∧
    sh.sessionIdEcho = sid ∧ sh.cipherSuite ∈ suites ∧ sh.compression = 0 ∧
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
      obtain ⟨hlv, h43, hv, hsid, hcs, hcomp, hext⟩ := checkHelloCommon_none _ _ _ _ hc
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

/-- **T13 — downgrade protection (§4.2.3).**
"TLS 1.3 clients receiving a ServerHello indicating TLS 1.2 or below MUST check that the last 8
bytes are not equal to either of these values. ... If a match is found, the client MUST abort the
handshake with an "illegal_parameter" alert."

Proved: a ServerHello without supported_versions (i.e. one indicating TLS 1.2 or below) whose
random ends in `DOWNGRD\x01` or `DOWNGRD\x00` makes `helloStep` abort with `illegal_parameter`
(47); without the sentinel it aborts with `protocol_version` (70) (Appendix E.1: the client only
offers TLS 1.3). By T12 no such ServerHello is ever accepted. -/
theorem T13_downgrade (sid : ByteArray) (g : Nat) (hrr : Option ServerHello) (sh : ServerHello)
    (suites : List Nat)
    (hH : sh.isHRR = false) (hlv : 0x0300 < sh.legacyVersion) (h43 : 43 ∉ sh.extTypes)
    (hs : sh.random.extract 24 32 = downgradeTLS12 ∨ sh.random.extract 24 32 = downgradeTLS11) :
    helloStep sid g hrr sh suites = .abort 47 := by
  have hc : checkHelloCommon sid [43, 51] sh suites = some 47 := by
    have : ¬ sh.legacyVersion ≤ 0x0300 := by omega
    simp [checkHelloCommon, this, h43, hs]
  simp [helloStep, hH, hc]

theorem T13_tls12 (sid : ByteArray) (g : Nat) (hrr : Option ServerHello) (sh : ServerHello)
    (suites : List Nat)
    (hH : sh.isHRR = false) (hlv : 0x0300 < sh.legacyVersion) (h43 : 43 ∉ sh.extTypes)
    (hs : ¬ (sh.random.extract 24 32 = downgradeTLS12 ∨ sh.random.extract 24 32 = downgradeTLS11)) :
    helloStep sid g hrr sh suites = .abort 70 := by
  have hc : checkHelloCommon sid [43, 51] sh suites = some 70 := by
    have : ¬ sh.legacyVersion ≤ 0x0300 := by omega
    simp only [checkHelloCommon, this, ↓reduceIte]
    simp only [List.contains_eq_mem, h43, decide_false, Bool.not_false, ↓reduceIte, hs]
  simp [helloStep, hH, hc]

theorem T13_ssl3 (sid : ByteArray) (g : Nat) (hrr : Option ServerHello) (sh : ServerHello)
    (suites : List Nat) (hH : sh.isHRR = false) (hlv : sh.legacyVersion ≤ 0x0300) :
    helloStep sid g hrr sh suites = .abort 70 := by
  simp [helloStep, checkHelloCommon, hH, hlv]

/-- **T14 — HelloRetryRequest (§4.2.4, §4.3.8, §4.3.2).**
"If a client receives a second HelloRetryRequest in the same connection ..., it MUST abort the
handshake with an "unexpected_message" alert." "Clients MUST abort the handshake with an
"illegal_parameter" alert if the HelloRetryRequest would not result in any change in the
ClientHello." "Upon receipt of a HelloRetryRequest, the client MUST check the legacy_version,
legacy_session_id_echo, cipher_suite, and legacy_compression_method as specified in Section 4.2.3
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
theorem T14_second_hrr (sid : ByteArray) (g : Nat) (h0 sh : ServerHello) (suites : List Nat)
    (hH : sh.isHRR = true) :
    helloStep sid g (some h0) sh suites = .abort 10 := by
  simp [helloStep, hH]

theorem T14_retry (sid : ByteArray) (g g' : Nat) (sh : ServerHello) (cookie : Option ByteArray)
    (suites : List Nat) (h : helloStep sid g none sh suites = .retry g' cookie) :
    sh.isHRR = true ∧ sh.legacyVersion = 0x0303 ∧ sh.version = 0x0304 ∧ sh.sessionIdEcho = sid ∧
    sh.cipherSuite ∈ suites ∧ sh.compression = 0 ∧ sh.extTypes.Nodup ∧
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
      obtain ⟨hlv, _, hv, hsid, hcs, hcomp, hext⟩ := checkHelloCommon_none _ _ _ _ hc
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

theorem T14_no_change (sid : ByteArray) (g : Nat) (sh : ServerHello) (suites : List Nat)
    (hH : sh.isHRR = true) (hc : checkHelloCommon sid [43, 51, 44] sh suites = none)
    (hsame : (51 ∈ sh.extTypes ∧ sh.keyShareGroup = g) ∨ (51 ∉ sh.extTypes ∧ sh.cookie = none)) :
    helloStep sid g none sh suites = .abort 47 := by
  simp only [helloStep, hH, ↓reduceIte, Option.isSome_none, Bool.false_eq_true, hc]
  rcases hsame with ⟨h51, hg⟩ | ⟨h51, hck⟩
  · subst hg
    by_cases hx : sh.keyShareGroup = GROUP_X25519 ∨ sh.keyShareGroup = GROUP_SECP256R1
    · simp [h51, hx]
    · simp [h51, hx]
  · simp [h51, hck]

/-! ## Client: the server's encrypted flight (RFC 9846 §4.4, §4.5, Appendix A) -/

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

/-- **T15a — handshake message order (§4, §4.4.1, §4.5.3, Appendix A).**
"Protocol messages MUST be sent in the order defined in Section 4.5.1 and shown in the diagrams in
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

theorem certificateChain_ok (body : ByteArray) (certs : List ByteArray)
    (h : certificateChain body = .ok certs) :
    certs ≠ [] ∧ ∃ ctx es, Parser.run parseCertificateCtx body = .ok (ctx, es) ∧ ctx.size = 0 ∧
      certs = es.map (·.1) ∧ ∀ e ∈ es, e.2.size = 0 := by
  unfold certificateChain at h
  split at h
  · cases h
  · rename_i ctx es hp
    split at h
    · cases h
    · rename_i hctx
      split at h
      · cases h
      · rename_i hne
        split at h
        · cases h
        · rename_i hext
          simp only [Except.ok.injEq] at h
          subst h
          refine ⟨?_, ctx, es, hp, by simpa using hctx, rfl, ?_⟩
          · intro hm
            apply hne
            cases es with
            | nil => rfl
            | cons e es => simp at hm
          · intro e he
            cases hs : e.2.size with
            | zero => rfl
            | succ n => exact absurd (List.any_eq_true.mpr ⟨e, he, by simp [hs]⟩) hext

/-- **T15b — the client's view of the server's flight (§4.4.1, §4.5.2, §4.5.3, §4.5.4).**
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
    have hcne : certs ≠ [] := (certificateChain_ok _ _ hcc).1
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

/-- **T16 — Finished verification (§4.5.4).**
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

/-- **T17 — CertificateVerify (§4.5.3).**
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

/-- **T17b — which algorithm, hash and curve each scheme means (§4.3.3).** "ecdsa_secp256r1_sha256"
(0x0403) is ECDSA on P-256 with SHA-256, "ecdsa_secp384r1_sha384" (0x0503) ECDSA on P-384 with
SHA-384, "rsa_pss_rsae_sha256/384/512" (0x0804/0x0805/0x0806) RSASSA-PSS with SHA-256/384/512
(MGF1 with the same hash, salt length = hash length). Every other scheme or key type is refused
(`verifyCV_scheme`). -/
theorem cv_scheme_table (pk : RSA.PublicKey) (cv : String) (pt sig th : ByteArray) :
    let m := X509.certVerifyContent th
    X509.verifyCertificateVerify (.ec cv pt) 0x0403 sig th =
      (cv == X509.OID_P256 && EC.verifyDer EC.P256 pt .sha256 m sig) ∧
    X509.verifyCertificateVerify (.ec cv pt) 0x0503 sig th =
      (cv == X509.OID_P384 && EC.verifyDer EC.P384 pt .sha384 m sig) ∧
    X509.verifyCertificateVerify (.rsa pk) 0x0804 sig th = RSA.verifyPss pk .sha256 m sig ∧
    X509.verifyCertificateVerify (.rsa pk) 0x0805 sig th = RSA.verifyPss pk .sha384 m sig ∧
    X509.verifyCertificateVerify (.rsa pk) 0x0806 sig th = RSA.verifyPss pk .sha512 m sig :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **T18 — the server's Certificate message (§4.5.2, §4.5.2.4).**
"The server's certificate_list MUST always be non-empty." "If the server supplies an empty
Certificate message, the client MUST abort the handshake with a "decode_error" alert."
"certificate_request_context: ... in the case of server authentication, this field SHALL be zero
length."

"[Extensions in CertificateEntry] MUST correspond to one from the client's ClientHello"; an
unsolicited extension is "unsupported_extension" (§4.3).

Proved: `certificateChain` (called by `flightStep` on the Certificate message, T15b) returns a
non-empty list only, from a message whose context, as read from the wire (byte 0 is its length,
`parseCertificateCtx_ctx`), is empty, and whose entries carry no extensions (the client asks for
none); an empty list or an unparsable message is `decode_error` (50), a non-empty context
`illegal_parameter` (47), an entry extension `unsupported_extension` (110). -/
theorem T18_certificate (body : ByteArray) (certs : List ByteArray)
    (h : certificateChain body = .ok certs) :
    certs ≠ [] ∧ ∃ ctx es, Parser.run parseCertificateCtx body = .ok (ctx, es) ∧
      ctx = body.extract 1 (1 + rd8 body 0) ∧ ctx.size = 0 ∧ certs = es.map (·.1) ∧
      ∀ e ∈ es, e.2.size = 0 := by
  obtain ⟨hne, ctx, es, hp, hc, hm, he⟩ := certificateChain_ok body certs h
  exact ⟨hne, ctx, es, hp, parseCertificateCtx_ctx body ctx es hp, hc, hm, he⟩

theorem T18_empty (body : ByteArray) (ctx : ByteArray)
    (hp : Parser.run parseCertificateCtx body = .ok (ctx, [])) (hctx : ctx.size = 0) :
    certificateChain body = .error 50 := by
  simp [certificateChain, hp, hctx]

theorem T18_entry_extension (body : ByteArray) (ctx : ByteArray) (es : List (ByteArray × ByteArray))
    (hp : Parser.run parseCertificateCtx body = .ok (ctx, es)) (hctx : ctx.size = 0)
    (he : ∃ e ∈ es, e.2.size ≠ 0) : certificateChain body = .error 110 := by
  obtain ⟨e, hm, hs⟩ := he
  have hne : es.isEmpty = false := by cases es <;> simp_all
  have hany : es.any (fun e => e.2.size != 0) = true :=
    List.any_eq_true.mpr ⟨e, hm, by simpa using hs⟩
  simp [certificateChain, hp, hctx, hne, hany]

/-! ## Certificates and keys: DER, RFC 5280, SEC1 (T35–T41, T53–T54)

The specifications used here are independent of the parsers: `Der.Value.encode` (the X.690 DER
encoder, `LeanTLS.Der.Spec`), the RFC 5280 structures and their well-formedness
(`LeanTLS.Der.X509Spec`), the curve equation (`Der.OnCurve`), and the path conditions
(`X509.ValidPath`, `X509.CaValid`, `X509.NcOk`, `LeanTLS.Spec.X509Props`). -/

/-- **T35 — DER (X.690 §8.1, §10; RFC 5280 §4.1: certificates are DER encoded).**
Proved: `Der.decode` accepts exactly the DER encodings of well-formed values (`v.WF`: low tag
numbers, the constructed bit right, lengths below 2^32) and nothing else; trailing octets are
refused; every value has one encoding, so the decoded value is unique; and in particular the
indefinite length form, a long length form for a length below 128, a length with a leading zero
octet and the high tag number form are refused. -/
theorem T35_der (s : List Nat) (v : Der.Value) (r : List Nat) :
    (Der.decode s = some v ↔ v.WF ∧ s = v.encode) ∧
    (∀ w : Der.Value, v.WF → w.WF → v.encode = w.encode → v = w) ∧
    Der.readLen (128 :: r) = none ∧
    (∀ k ds, 1 ≤ k ∧ k ≤ 4 → ds.length = k → Der.valB 256 ds < 128 →
      Der.readLen ((128 + k) :: (ds ++ r)) = none) ∧
    (∀ k ds, 1 ≤ k ∧ k ≤ 4 → (0 :: ds).length = k →
      Der.readLen ((128 + k) :: (0 :: ds ++ r)) = none) ∧
    (∀ t, t % 32 = 31 → Der.header (t :: r) = none) :=
  ⟨Der.decode_iff s v,
   fun w hv hw he => (Der.encode_inj v w [] [] hv hw (by simp [he])).1,
   Der.readLen_indefinite r,
   fun k ds hk hl hv => Der.readLen_nonminimal_short k ds r hk hl hv,
   fun k ds hk hl => Der.readLen_leading_zero k ds r hk hl,
   fun t ht => Der.header_highTag t r ht⟩

/-- **T36 — the certificate (RFC 5280 §4.1, §4.1.1.2, §4.1.2.5).**
"This field MUST contain the same algorithm identifier as the signature field in the sequence
tbsCertificate." Proved: `Der.parseCertificate` accepts exactly the DER encodings of well-formed
`Certificate`s (`Certificate.WF`: version, names, validity times that are real dates, SPKI,
distinct extension OIDs, extensions only in v3, outer `signatureAlgorithm` = TBS `signature`);
`X509.parse` (used for every certificate the client receives and every trust anchor it loads)
accepts only those; and the bytes the signature is checked over (`Cert.tbs`) are exactly the
TBSCertificate, right after the outer header and followed only by signatureAlgorithm and
signatureValue. -/
theorem T36_certificate (der : ByteArray) (c : X509.Cert) (C : Der.Certificate) :
    (Der.parseCertificate (Der.octets der) = some C ↔
      C.WF ∧ (Der.certV C).WF ∧ Der.octets der = (Der.certV C).encode) ∧
    (X509.parse der = .ok c → ∃ C : Der.Certificate, C.WF ∧ (Der.certV C).WF ∧
      Der.octets der = (Der.certV C).encode ∧ Der.octets c.tbs = (Der.tbsV C.tbs).encode ∧
      Der.octets der = [0x30] ++
        Der.encLen (Der.encodeAll [Der.tbsV C.tbs, Der.algV C.sigAlg, Der.bitsV C.sig]).length ++
        Der.octets c.tbs ++ (Der.algV C.sigAlg).encode ++ (Der.bitsV C.sig).encode) :=
  ⟨Der.parseCertificate_iff _ _, X509.parse_tbs⟩

/-- **T37 — extensions fail closed (RFC 5280 §4.2).**
Proved: in a certificate `X509.parse` accepts, every basicConstraints, keyUsage,
subjectAltName, extendedKeyUsage and nameConstraints extension, critical or not, is exactly one
DER value of its RFC 5280 type, well formed (keyUsage: at least one bit, no trailing zero bits;
extendedKeyUsage: at least one OID; subjectAltName: at least one name, dNSName IA5, iPAddress 4
or 16 octets; nameConstraints: permitted or excluded present, dNSName and iPAddress bases only).
A malformed value is a rejection, never "extension absent"; with T36, so is a malformed time
(month 13, February 30). -/
theorem T37_extensions (der : ByteArray) (c : X509.Cert) (h : X509.parse der = .ok c) :
    ∃ C : Der.Certificate, C.WF ∧ Der.octets der = (Der.certV C).encode ∧
      ∀ e ∈ C.tbs.exts.getD [],
      (e.oid = Der.oidBasicConstraints → ∃ b, (Der.bcV b).WF ∧ e.value = (Der.bcV b).encode) ∧
      (e.oid = Der.oidKeyUsage → ∃ b, Der.KuWF b ∧ (Der.bitsV b).WF ∧ e.value = (Der.bitsV b).encode) ∧
      (e.oid = Der.oidSubjectAltName →
        ∃ l, Der.SanWF l ∧ (Der.sanV l).WF ∧ e.value = (Der.sanV l).encode) ∧
      (e.oid = Der.oidExtKeyUsage →
        ∃ l, Der.EkuWF l ∧ (Der.ekuV l).WF ∧ e.value = (Der.ekuV l).encode) ∧
      (e.oid = Der.oidNameConstraints →
        ∃ n, Der.NConsWF n ∧ (Der.ncV n).WF ∧ e.value = (Der.ncV n).encode) :=
  X509.parse_exts_wf h

/-- **T38 — certificate keys (RFC 9846 §4.3.3; RFC 3279 §2.3.1; RFC 5480 §2.1.1).**
"If the public key is carried in an X.509 certificate, it MUST use the rsaEncryption OID." "The
keys found in certificates MUST also be of appropriate type for the signature algorithms they are
used with." Proved: an RSA key of an accepted certificate comes from an rsaEncryption SPKI with
NULL parameters, is the exact DER `RSAPublicKey` of the SPKI, has a modulus of 1024 to 8192 bits
and an odd exponent `3 ≤ e < 2^32`; an EC key is a P-256 or P-384 named-curve key whose point is
on that curve (and its curve name is the SPKI's curve, which `verifyCertificateVerify` compares
with the scheme's curve, T17b). -/
theorem T38_keys (der : ByteArray) (c : X509.Cert) (h : X509.parse der = .ok c) :
    (∀ pk, c.key = .rsa pk → ∃ C : Der.Certificate, Der.octets der = (Der.certV C).encode ∧
      C.tbs.spki.alg = ⟨X509.rsaArcs, some Der.nullV⟩ ∧
      C.tbs.spki.key.bytes = (X509.rsaPubV pk.n pk.e).encode ∧
      2 ^ 1023 ≤ pk.n ∧ pk.n < 2 ^ 8192 ∧ 3 ≤ pk.e ∧ pk.e < 2 ^ 32 ∧ pk.e % 2 = 1) ∧
    (∀ cv pt, c.key = .ec cv pt → ∃ C : Der.Certificate, Der.octets der = (Der.certV C).encode ∧
      X509.EcKeyOk C.tbs.spki cv pt) :=
  ⟨fun _ hk => X509.parse_rsa_key h hk, fun _ _ hk => X509.parse_ec_key h hk⟩

/-- **T39 — elliptic curve points (RFC 9846 §4.3.8.2, §7.4.2; SEC1 §2.3.3–2.3.4).**
"peers MUST validate each other's public value Q by ensuring that the point is a valid point on
the elliptic curve." "leading zeros found in this octet string MUST NOT be truncated." Proved:
`decodePoint` for P-256 and P-384 (used for ECDH key shares, certificate keys and ECDSA keys)
accepts exactly the uncompressed encodings `04 ‖ X ‖ Y` of points with coordinates below `p` on
the curve; and `EC.p256Shared` (the client's and the server's secp256r1 ECDH) returns a secret
only for such a peer share, always exactly 32 octets. -/
theorem T39_ec_points (b : ByteArray) (q : EC.Curve.Jac) (d : Nat) (z : ByteArray) :
    (EC.P256.decodePoint b = some q ↔
      ∃ x y, q = (x, y, 1) ∧ Der.OnCurve EC.P256 x y ∧ b = EC.P256.encodePoint x y) ∧
    (EC.P384.decodePoint b = some q ↔
      ∃ x y, q = (x, y, 1) ∧ Der.OnCurve EC.P384 x y ∧ b = EC.P384.encodePoint x y) ∧
    (EC.p256Shared d b = some z →
      z.size = 32 ∧ ∃ x y, Der.OnCurve EC.P256 x y ∧ b = EC.P256.encodePoint x y) :=
  ⟨Der.decodePoint_iff _ Der.fits256 b q, Der.decodePoint_iff _ Der.fits384 b q,
   Der.p256Shared_spec⟩

/-- **T40 — certification path (RFC 5280 §6.1, §4.2.1.9, §4.2.1.10, §4.2.1.12).**
Proved: a chain `validate` accepts has a path from the leaf (the first certificate) through
certificates the server sent to a trust anchor, in which every certificate that signs another one
— intermediates and the trust anchor alike — is a CA (`cA`, `keyCertSign` if keyUsage is
present) inside its validity period, without unknown critical extensions, with serverAuth or
anyExtendedKeyUsage if it has extendedKeyUsage, and whose name constraints (dNSName and
iPAddress, permitted and excluded, critical or not) the leaf's names satisfy (`CaValid`,
`NcOk`); a signing trust anchor's name constraints hold for every certificate of the path
(see T66 for the intermediates' own names and the name-matching rule); `ValidPath` adds
pathLenConstraint and the leaf's own checks. -/
theorem T40_path (roots : List X509.Cert) (chain : List ByteArray) (host : String) (now : Int)
    (leaf : X509.Cert) (h : X509.validate roots chain host now = .ok leaf) :
    X509.ValidPath roots now host chain leaf ∧
    ∃ ints : List X509.Cert, (∀ i ∈ ints, X509.CaValid now leaf i) ∧
      ∃ r ∈ roots, r.der = (ints.getLast?.getD leaf).der ∨
        (Der.NameMatch r.subjectName (ints.getLast?.getD leaf).issuerName ∧
          X509.signedBy (ints.getLast?.getD leaf) r.key = true ∧ X509.CaValid now leaf r ∧
          ∀ x ∈ ints.reverse ++ [leaf], X509.NcOk r x) :=
  ⟨X509.validate_sound roots chain host now leaf h, X509.validate_cas roots chain host now leaf h⟩

/-- **T40b — bounded work.** Whatever the server sends, path building does at most
`(maxPool+1)·(maxPool+R)` signature checks, and each RSA key from the server's chain has a
modulus below `2^8192` and an exponent whose square-and-multiply takes at most 32 steps. -/
theorem T40b_work (roots : List X509.Cert) (chain : List ByteArray) (now : Int) (leaf : X509.Cert) :
    X509.sigChecks roots (X509.poolOf chain) now leaf ≤
      (X509.maxPool + 1) * (X509.maxPool + roots.length) ∧
    ∀ x ∈ X509.poolOf chain, ∀ pk, x.key = .rsa pk → Nat.log2 pk.e + 1 ≤ 32 ∧ pk.n < 2 ^ 8192 :=
  ⟨X509.validate_sigChecks roots chain now leaf, fun _ hx _ hk => X509.poolOf_keys hx hk⟩

/-- **T41 — certificate signature algorithms (RFC 9846 §4.5.2.4, §4.3.3, §9.1).**
"Any endpoint receiving any certificate which it would need to validate using any signature
algorithm using an MD5 hash MUST abort the handshake with a "bad_certificate" alert." "The
length of the Salt MUST be equal to the length of the output of the digest algorithm."
Proved: a certificate signature is accepted only for one of the seven algorithms of
`sigAlgNames` (RSA PKCS#1 v1.5 and ECDSA with SHA-256/384/512, RSASSA-PSS), so never for MD5 or
SHA-1 (a chain that would need one fails `validate`, which the client answers with
bad_certificate); an RSASSA-PSS certificate signature has salt length = hash length. -/
theorem T41_sig_algs (der : ByteArray) (c : X509.Cert) (k : X509.PubKey)
    (h : X509.parse der = .ok c) :
    (X509.signedBy c k = true → ∃ C : Der.Certificate, Der.octets der = (Der.certV C).encode ∧
      C.sigAlg.oid ∈ X509.sigAlgNames.map (·.1)) ∧
    [1, 2, 840, 113549, 1, 1, 4] ∉ X509.sigAlgNames.map (·.1) ∧
    [1, 2, 840, 113549, 1, 1, 5] ∉ X509.sigAlgNames.map (·.1) ∧
    [1, 2, 840, 10045, 4, 1] ∉ X509.sigAlgNames.map (·.1) ∧
    (∀ hh n, c.sigAlg = X509.OID_RSA_PSS → c.pss = some (hh, n) → n = hh.len) :=
  ⟨fun hs => X509.parse_signedBy_alg h hs, X509.md5_sha1_refused.1, X509.md5_sha1_refused.2.1,
   X509.md5_sha1_refused.2.2.1, fun _ _ hc hp => X509.parse_pss_salt h hc hp⟩

/-- **T41b — a certificate that does not validate is a bad_certificate (§4.5.2.4).**
"... MUST abort the handshake with a "bad_certificate" alert." Proved: when the chain in the
server's Certificate message is refused by the chain check (`X509.validate`, which refuses every
chain that needs an MD5 or SHA-1 signature, T41), `flightStep` fails with alert 42
(bad_certificate); and the three mandatory certificate algorithms of §9.1 dispatch to
RSASSA-PKCS1-v1_5/SHA-256, RSASSA-PSS/SHA-256 (salt 32) and ECDSA P-256/SHA-256. -/
theorem T41b_bad_certificate (serverHs : ByteArray) (v : List ByteArray → Except String X509.Cert)
    (f : Flight) (body : ByteArray) (certs : List ByteArray) (e : String)
    (hs : f.st = .waitCertCR) (hc : certificateChain body = .ok certs) (hv : v certs = .error e) :
    ∃ m, flightStep serverHs (some v) f 11 body = .error (42, m) := by
  unfold flightStep
  simp [hs, hc, hv]

/-- **T53 — the server's certificate list (RFC 9846 §4.5.2).**
"The server's certificate_list MUST always be non-empty." "The sender's certificate MUST come in
the first CertificateEntry in the list." Proved: an `Identity` the server loads
(`Identity.ofPem`) has a non-empty chain, in file order, whose first certificate parses
(`X509.parse`, T36) and carries the public key of the server's private key (`matches`); the
server sends this chain in order (`certificateMsg chain`, T24). -/
theorem T53_server_identity (certPem keyPem : String) (id : Server.Identity)
    (h : Server.Identity.ofPem certPem keyPem = .ok id) :
    id.chain = X509.pemCerts certPem ∧ ∃ leafDer leaf, id.chain.head? = some leafDer ∧
      X509.parse leafDer = .ok leaf ∧ id.key.matches leaf.key = true := by
  unfold Server.Identity.ofPem at h
  dsimp only at h
  cases hd : (X509.pemCerts certPem).head? with
  | none => simp [hd] at h
  | some leafDer =>
    cases hl : X509.parse leafDer with
    | error e => simp [hd, hl] at h
    | ok leaf =>
      cases hk : Sign.parsePrivateKeyPem keyPem with
      | error e => simp [hd, hl, hk] at h
      | ok key =>
        by_cases hm : key.matches leaf.key = true
        · simp only [hd, hl, hk, hm, ↓reduceIte, Except.ok.injEq] at h
          subst h
          exact ⟨rfl, leafDer, leaf, hd, hl, hm⟩
        · simp [hd, hl, hk, hm] at h

/-- **T54 — the server certificate is X.509 v3 (RFC 9846 §4.5.2.2).**
"The certificate type MUST be X.509v3 [RFC5280]." Proved: the leaf of every chain the client
accepts is the DER encoding of a certificate with `version = 2` (v3): it names the host in a
subjectAltName entry (T40), and extensions exist only in v3 certificates (T36). -/
theorem T54_x509v3 (roots : List X509.Cert) (chain : List ByteArray) (host : String) (now : Int)
    (leaf : X509.Cert) (h : X509.validate roots chain host now = .ok leaf) :
    ∃ leafDer, chain.head? = some leafDer ∧
      ∃ C : Der.Certificate, Der.octets leafDer = (Der.certV C).encode ∧ C.tbs.version = 2 := by
  obtain ⟨leafDer, hd, hp, hl, -⟩ := X509.validate_sound roots chain host now leaf h
  have hn : leaf.dnsNames ≠ [] ∨ leaf.ipAddrs ≠ [] := by
    cases hip : IP.hostIP host with
    | some ip =>
      right; intro he; have := hl.host.1 ip hip; rw [he] at this; simp at this
    | none =>
      left; obtain ⟨-, n, hn, -⟩ := hl.host.2 hip; intro he; rw [he] at hn; simp at hn
  exact ⟨leafDer, hd, X509.parse_v3_of_names hp hn⟩

/-- **T19 — extension rules (§4.3, §4.4.1).**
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

/-! ## Both sides: after the handshake (RFC 9846 §4.7.3, §4.3.x) -/

/-- **T20 — KeyUpdate and other post-handshake messages (§4.7.3, §5.1, §4.7.2, §4.6, §4.2.2).**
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
`handlePost`; on `keyUpdate` they switch the receiving key, and on a request send a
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

/-- **T21 — X25519 shared secret checks (§7.4.2, §4.3.8.2).**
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

/-- **T22 — what the client offers (§4.2.2, §4.3.1, §4.3.3, §4.3.8, §9.1, Appendix E.5).**
"the legacy_version field MUST be set to 0x0303"; "For every TLS 1.3 ClientHello, this vector
[legacy_compression_methods] MUST contain exactly one byte, set to zero"; "Implementations of this
specification MUST send this extension [supported_versions] in the ClientHello containing all
versions of TLS which they are prepared to negotiate"; "Clients MUST NOT offer multiple
KeyShareEntry values for the same group"; "In particular, MD5 [SLOTH], SHA-224, and DSA MUST NOT
be used"; "Implementations MUST NOT send a ClientHello.legacy_version ... set to 0x0300 or less".

Proved: `clientHelloBody` (the only ClientHello `connect` sends) is legacy_version 0x0303, the
random, the session id, the cipher suites `suites` (`connect` passes `offeredSuites cfg`, which
only ever contains TLS_CHACHA20_POLY1305_SHA256 and TLS_AES_128_GCM_SHA256, by default in that
order), compression methods
`[0]`, and extensions server_name (only for a DNS name, `serverNameExt`, T22b),
supported_groups = [X25519, P-256], signature_algorithms, signature_algorithms_cert (T44),
ALPN, supported_versions = [0x0304], psk_key_exchange_modes, one key_share entry, and the cookie
only when echoing one; the offered signature schemes contain no MD5/SHA-1/SHA-224 hash
(code points with hash byte ≥ 4) and no DSA (signature byte 2), and the legacy RSASSA-PKCS1-v1_5
schemes (0x0401, 0x0501, 0x0601, for certificate signatures only) come last ("Clients offering
these values MUST list them as the lowest priority", §4.2.3). (By definition; T14 shows the
key share group of a second ClientHello is X25519 or P-256.) -/
theorem T22_client_hello (r sid : ByteArray) (g : Nat) (pub : ByteArray) (host : String)
    (cookie : Option ByteArray) (suites : List Nat) :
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
    offeredSuites [] = [0x1303, 0x1301] :=
  ⟨rfl, by decide, rfl, fun cfg s hs => offeredSuites_supported cfg s hs, rfl⟩

/-- **T22b — no SNI for IP address literals (RFC 6066 §3, required by §9.2).** "Literal IPv4 and
IPv6 addresses are not permitted in "HostName"."
Proved: for a host that is an IP literal (`IP.isIPLiteral`: every address `IP.hostIP` parses,
and numeric-looking hosts), `serverNameExt` (the first extension of `clientHelloBody`, T22) is
empty, so the ClientHello carries no server_name extension; for any other host it is exactly
`server_name = host_name(host)`. -/
theorem T22_no_sni_for_ip (host : String) :
    (IP.isIPLiteral host = true → serverNameExt host = ByteArray.empty) ∧
    (IP.isIPLiteral host = false →
      serverNameExt host = ext 0 (vec16 (u8 0 ++ vec16 (ofString host)))) :=
  ⟨serverNameExt_ip host, serverNameExt_name host⟩

/-! ## Server (RFC 9846 §4.2.1, §4.2.2, §4.3, §9.2) -/

theorem negotiate_accept' (ch : ClientHello) (scheme g : Nat) (k : ByteArray) (sc : Nat)
    (alpn : Bool) (h : negotiate ch scheme = .accept g k sc alpn) :
    0x0304 ∈ ch.versions ∧ (∃ s, pickSuite ch = some s) ∧ scheme ∈ ch.sigAlgs ∧
    sc = scheme ∧ (g, k) ∈ ch.shares ∧
    ((g = GROUP_X25519 ∧ k.size = 32) ∨ (g = GROUP_SECP256R1 ∧ k.size = 65)) ∧
    alpn = ch.alpn.contains http11 ∧ (ch.alpn = [] ∨ http11 ∈ ch.alpn) := by
  unfold negotiate at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  rename_i h3
  split at h; · cases h
  split at h; · cases h
  rename_i h4
  have h1 : 0x0304 ∈ ch.versions := by simpa using h1
  have h2 := pickSuite_isSome ch h2
  have h3 : scheme ∈ ch.sigAlgs := by simpa using h3
  split at h
  · rename_i g' k' hf
    simp only [Choice.accept.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨hm, hs⟩ := findShare_some ch _ _ hf
    exact ⟨h1, h2, h3, rfl, hm, hs, rfl, alpn_ok_of ch h4⟩
  · split at h <;> cases h

theorem checkClientHello_none (ch : ClientHello) (h : checkClientHello ch = none)
    (hv : 0x0304 ∈ ch.versions) :
    ch.legacyVersion = 0x0303 ∧ ch.compression.toList = [0] ∧ ch.extTypes.Nodup ∧
    13 ∈ ch.extTypes ∧ (41 ∈ ch.extTypes ∨ 10 ∈ ch.extTypes) ∧
    (10 ∈ ch.extTypes ↔ 51 ∈ ch.extTypes) ∧ (41 ∈ ch.extTypes → ch.extTypes.getLast? = some 41) ∧
    ∀ s ∈ ch.shares, s.1 ∈ ch.groups := by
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
  rename_i h7c
  split at h; · cases h
  rename_i h8
  refine ⟨by omega, by simpa using h3, by simpa using h4, by simpa using h5, ?_, ?_, ?_, ?_⟩
  · by_cases h41 : 41 ∈ ch.extTypes
    · exact Or.inl h41
    · right; simpa [h41] using h6
  · have := h7; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this
    simpa using this
  · intro h41
    exact Classical.byContradiction fun hn => h7c (by simp [h41, hn])
  · intro s hs
    have := h8
    simp only [List.any_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_exists, not_and] at this
    have := this s hs
    simpa using this

/-- **T23 — what the server accepts (§4.2.1, §4.2.2, §4.3, §4.3.1, §4.3.3, §4.3.8, §4.5.3,
§9.2, Appendix E.5).**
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
is sent and the handshake fails) accepts, the client offered TLS 1.3 in supported_versions, a
cipher suite we implement (`pickSuite` finds one; `pickSuite_some`: the server's choice is one the
client offered, ChaCha20-Poly1305 whenever offered, else AES-128-GCM) and the certificate's
signature scheme (which the server then signs with, T24), the
chosen key share is one the client sent, of the right size, for X25519 or P-256 and for a group in
its supported_groups; legacy_version was 0x0303 (RFC 9846 §4.2.2); compression was exactly `[0]`; no
extension type was repeated; signature_algorithms was present; supported_groups and key_share
were either both present or both absent (and supported_groups present unless pre_shared_key
was); pre_shared_key, if present, was the last extension; and the server answers with ALPN
exactly when the client offered http/1.1, and refuses a client whose ALPN list lacks it.
(The parser reads every extension: `Parser.sub` refuses leftovers, so "no extension type was
repeated" is about the whole block.) -/
theorem T23_server_accepts (ch : ClientHello) (scheme g : Nat) (k : ByteArray) (sc : Nat)
    (alpn : Bool) (h : serverChoice ch scheme = .accept g k sc alpn) :
    0x0304 ∈ ch.versions ∧ (∃ s, pickSuite ch = some s) ∧ scheme ∈ ch.sigAlgs ∧
    sc = scheme ∧ (g, k) ∈ ch.shares ∧ g ∈ ch.groups ∧
    ((g = GROUP_X25519 ∧ k.size = 32) ∨ (g = GROUP_SECP256R1 ∧ k.size = 65)) ∧
    ch.legacyVersion = 0x0303 ∧ ch.compression.toList = [0] ∧ ch.extTypes.Nodup ∧
    13 ∈ ch.extTypes ∧ (41 ∈ ch.extTypes ∨ 10 ∈ ch.extTypes) ∧
    (10 ∈ ch.extTypes ↔ 51 ∈ ch.extTypes) ∧
    (41 ∈ ch.extTypes → ch.extTypes.getLast? = some 41) ∧
    alpn = ch.alpn.contains http11 ∧ (ch.alpn = [] ∨ http11 ∈ ch.alpn) := by
  unfold serverChoice at h
  split at h
  · cases h
  · rename_i hc
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := negotiate_accept' ch scheme g k sc alpn h
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := checkClientHello_none ch hc h1
    exact ⟨h1, h2, h3, h4, h5, c8 _ h5, h6, c1, c2, c3, c4, c5, c6, c7, h7, h8⟩

theorem privKey_scheme (k : Sign.PrivKey) : k.scheme = 0x0403 ∨ k.scheme = 0x0804 := by
  cases k <;> simp [Sign.PrivKey.scheme]

/-- **T24 — the server's flight (§4.4.1, §4.5.1–§4.5.4, §4.3.3).**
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

/-- **T25 — ServerHello and EncryptedExtensions as sent (§4.2.3, §4.3, §4.3.1, App. E.4).**
"the legacy_version field MUST be set to 0x0303"; "legacy_compression_method: A single byte which
MUST have the value 0"; "The ServerHello MUST only include extensions which are required to
establish the cryptographic context and negotiate the protocol version. All TLS 1.3 ServerHello
messages MUST contain the "supported_versions" extension."; "A server which negotiates TLS 1.3
MUST respond by sending a "supported_versions" extension containing the selected version value
(0x0304). It MUST set the ServerHello.legacy_version field to 0x0303 (TLS 1.2)."

Proved (by definition): `serverHello` (sent by `Server.accept` with the client's session id,
`ch.sessionId`, as the echo) is legacy_version 0x0303 ‖ random ‖ the echoed session id ‖
the cipher suite `suite` (`Server.accept` passes `pickSuite` of the ClientHello it accepted) ‖
compression 0 ‖ exactly two extensions, supported_versions =
0x0304 and key_share; EncryptedExtensions carries only ALPN = http/1.1 and only when `alpn`
(which by T23 means the client offered http/1.1), otherwise nothing. -/
theorem T25_server_hello (r sid : ByteArray) (g : Nat) (pub : ByteArray) (suite : Nat)
    (alpn : Bool) :
    serverHello r sid g pub suite =
      Record.hsMsg 2 (be16 0x0303 ++ r ++ vec8 sid ++ be16 suite ++ u8 0 ++
        vec16 (ext 43 (be16 0x0304) ++ ext 51 (be16 g ++ vec16 pub))) ∧
    encryptedExtensions alpn =
      Record.hsMsg 8 (vec16 (if alpn then ext 16 (vec16 (vec8 http11)) else ByteArray.empty)) :=
  ⟨rfl, rfl⟩

/-- **T26 — the server's message order (§4, §4.5.4, §5.1, Appendix A.2).**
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

/-- **T23b — the server's refusals (§4.2.2, §4.3.1, §4.3.3, §4.3.9, §9.2, Appendix E.2, E.5).**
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
    (ch.legacyVersion ≠ 0x0303 → serverChoice ch scheme = .alert 70) ∧
    (ch.legacyVersion = 0x0303 → 0x0304 ∉ ch.versions → serverChoice ch scheme = .alert 70) ∧
    (ch.legacyVersion = 0x0303 → 0x0304 ∈ ch.versions → ch.compression.toList ≠ [0] →
      serverChoice ch scheme = .alert 47) ∧
    (ch.legacyVersion = 0x0303 → 0x0304 ∈ ch.versions → ch.compression.toList = [0] →
      ch.extTypes.Nodup → 13 ∉ ch.extTypes → serverChoice ch scheme = .alert 109) ∧
    (checkClientHello ch = none → 41 ∈ ch.extTypes → 0x0304 ∈ ch.versions →
      45 ∈ ch.extTypes) := by
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 h4 h5 => ?_, ?_⟩
  · simp [serverChoice, checkClientHello, h]
  · have : checkClientHello ch = none := by
      simp [checkClientHello, h1, h2]
    simp only [serverChoice, this]
    unfold negotiate; simp [h2]
  · simp [serverChoice, checkClientHello, h1, h2, h3]
  · simp [serverChoice, checkClientHello, h1, h2, h3, h4, h5]
  · intro h h41 _
    by_cases h45 : 45 ∈ ch.extTypes
    · exact h45
    exfalso
    revert h
    unfold checkClientHello
    repeat' split
    all_goals simp_all

/-- **T23c — the server's alerts (§2.1, §4.2.1, §6).**
"If there is no overlap between the received "supported_groups" and the groups supported by the
server, then the server MUST abort the handshake with a "handshake_failure" or an
"insufficient_security" alert." "If the server is unable to negotiate a supported set of
parameters ..., it MUST abort the handshake with either a "handshake_failure" or
"insufficient_security" fatal alert."

Proved: `serverChoice` only ever answers with one of protocol_version (70), illegal_parameter
(47), missing_extension (109), handshake_failure (40) or no_application_protocol (120); and a
well-formed TLS 1.3 ClientHello (version, suite, signature scheme acceptable) whose
supported_groups lists neither X25519 nor P-256 gets handshake_failure (40), whatever its ALPN
list: the group check comes before the ALPN check. -/
theorem T23c_server_alerts (ch : ClientHello) (scheme a : Nat)
    (h : serverChoice ch scheme = .alert a) : a ∈ [70, 47, 109, 40, 120] := by
  have hc : ∀ b, checkClientHello ch = some b → b ∈ [70, 47, 109] := by
    intro b hb
    revert hb
    unfold checkClientHello
    repeat' split
    all_goals (intro hb; cases hb; try simp)
  have hn : negotiate ch scheme = .alert a → a ∈ [70, 40, 120, 47] := by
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

theorem T23c_no_group (ch : ClientHello) (scheme : Nat) (hc : checkClientHello ch = none)
    (hv : 0x0304 ∈ ch.versions) (hs' : ∃ s, pickSuite ch = some s)
    (hsig : scheme ∈ ch.sigAlgs)
    (hno : GROUP_X25519 ∉ ch.groups ∧ GROUP_SECP256R1 ∉ ch.groups) :
    serverChoice ch scheme = .alert 40 := by
  obtain ⟨s0, hs⟩ := hs'
  have hp : pickGroup ch = none := (pickGroup_none ch).2 hno
  unfold serverChoice
  rw [hc]
  unfold negotiate
  simp [hv, hs, hsig, hp]

/-- **T23d — HelloRetryRequest (§4.2.1, §4.2.4, §4.3.8).** "If the server selects an (EC)DHE
group and the client did not offer a compatible "key_share" extension in the initial
ClientHello, the server MUST respond with a HelloRetryRequest (Section 4.2.4) message."

Proved for `serverChoice` (called by `Server.accept`; on `retry g` it sends
`helloRetryRequest ch.sessionId g` (T25b) and the compatibility CCS, then reads a second
ClientHello and decides with `serverChoice2`, T23e): a ClientHello that passes the checks, offers
TLS 1.3, a suite we implement and the certificate's scheme, has an acceptable ALPN list, lists X25519 or
P-256 in supported_groups (`pickGroup`) but sent no key share for either gets a
HelloRetryRequest for that group; and `retry g` is answered only in that situation, with `g` a
group the client listed and that we support. -/
theorem T23d_hrr (ch : ClientHello) (scheme g : Nat) (hc : checkClientHello ch = none)
    (hv : 0x0304 ∈ ch.versions) (hs' : ∃ s, pickSuite ch = some s)
    (hsig : scheme ∈ ch.sigAlgs) (halpn : ch.alpn = [] ∨ http11 ∈ ch.alpn)
    (hg : pickGroup ch = some g)
    (hno : ∀ s ∈ ch.shares, s.1 ≠ GROUP_X25519 ∧ s.1 ≠ GROUP_SECP256R1) :
    serverChoice ch scheme = .retry g := by
  obtain ⟨s0, hs⟩ := hs'
  have h1 : ch.shares.find? (fun (g, k) => g == GROUP_X25519 && k.size == 32) = none := by
    rw [List.find?_eq_none]
    intro ⟨g', k⟩ hm
    have := (hno _ hm).1
    simp_all
  have h2 : ch.shares.find? (fun (g, k) => g == GROUP_SECP256R1 && k.size == 65) = none := by
    rw [List.find?_eq_none]
    intro ⟨g', k⟩ hm
    have := (hno _ hm).2
    simp_all
  have hf : findShare ch = none := by simp [findShare, h1, h2]
  have hany : (ch.shares.any fun (g', _) => g' == GROUP_X25519 || g' == GROUP_SECP256R1) = false := by
    rw [List.any_eq_false]
    intro ⟨g', k⟩ hm
    have := hno _ hm
    simp_all
  have ha : ¬ ch.alpn = [] → http11 ∈ ch.alpn := by
    intro hne; rcases halpn with h | h
    · exact absurd h hne
    · exact h
  unfold serverChoice
  rw [hc]
  unfold negotiate
  simp [hv, hs, hsig, hg, hf, hany] <;> exact ha

theorem T23d_retry_only (ch : ClientHello) (scheme g : Nat) (h : serverChoice ch scheme = .retry g) :
    checkClientHello ch = none ∧ 0x0304 ∈ ch.versions ∧ (∃ s, pickSuite ch = some s) ∧
    scheme ∈ ch.sigAlgs ∧ (ch.alpn = [] ∨ http11 ∈ ch.alpn) ∧ pickGroup ch = some g ∧
    g ∈ ch.groups ∧ (g = GROUP_X25519 ∨ g = GROUP_SECP256R1) ∧
    ∀ s ∈ ch.shares, s.1 ≠ GROUP_X25519 ∧ s.1 ≠ GROUP_SECP256R1 := by
  unfold serverChoice at h
  split at h; · cases h
  rename_i hc
  unfold negotiate at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  rename_i h3
  split at h; · cases h
  rename_i g0 hg0
  split at h; · cases h
  rename_i h4
  split at h; · cases h
  split at h; · cases h
  rename_i hany
  simp only [Choice.retry.injEq] at h
  subst h
  obtain ⟨hm, hgs⟩ := pickGroup_some ch _ hg0
  refine ⟨hc, by simpa using h1, pickSuite_isSome ch h2, by simpa using h3, alpn_ok_of ch h4, hg0, hm,
    hgs, ?_⟩
  intro ⟨g1, k1⟩ hs
  constructor <;> intro he <;> apply hany <;> exact List.any_eq_true.mpr ⟨_, hs, by simp_all⟩

/-- **T23e — the second ClientHello (§4.2.2, §4.2.4, §4.3.8, §4.3.10).** "the client MUST send
the same ClientHello without modification, except as follows: If a "key_share" extension was
supplied in the HelloRetryRequest, replacing the list of shares with a list containing a single
KeyShareEntry from the indicated group. Removing the "early_data" extension ... if one was
present." "[the server's share] MUST be in the same group as one of the client's shares."

Proved: `serverChoice2` (called by `Server.accept` on the second ClientHello after a
HelloRetryRequest for `group`) accepts only a ClientHello without early_data whose key_share is
exactly one share, for `group`, and then only that share, with everything T23 states for a first
ClientHello. -/
theorem T23e_second_hello (ch : ClientHello) (group scheme g : Nat) (k : ByteArray) (sc : Nat)
    (alpn : Bool) (h : serverChoice2 ch group scheme = .accept g k sc alpn) :
    g = group ∧ ch.shares.map (·.1) = [group] ∧ 42 ∉ ch.extTypes ∧
    serverChoice ch scheme = .accept g k sc alpn := by
  unfold serverChoice2 at h
  split at h; · cases h
  rename_i hc
  split at h; · cases h
  rename_i h42
  split at h; · cases h
  rename_i hsh
  split at h
  · rename_i g' k' sc' alpn' hn
    split at h
    · rename_i hg
      simp only [Choice.accept.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      refine ⟨by simpa using hg, by simpa using hsh, by simpa using h42, ?_⟩
      simp [serverChoice, hc, hn]
    · cases h
  · cases h
  · cases h

/-- **T23f — early data the server does not accept (§4.3.10).** "If the server ... ignore[s]
the extension ... it skips past early data by attempting to deprotect received records using
the handshake traffic key, discarding records which fail deprotection (up to the configured
max_early_data_size)."
Proved: `skipEarly` (applied by `Server.accept` to every record of the client's second flight
that `Dir.open` refuses) skips a record only if the client offered early_data, the failure is
`bad_record_mac`, and the bytes skipped stay within `maxEarlySkip`; anything else is fatal with
the failure's alert. -/
theorem T23f_skip_early (offered : Bool) (skipped len err n : Nat)
    (h : Server.skipEarly offered skipped len err = some n) :
    offered = true ∧ err = 20 ∧ n = skipped + len ∧ n ≤ Server.maxEarlySkip := by
  unfold Server.skipEarly at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    cases h
    exact ⟨hc.1.1, hc.1.2, rfl, hc.2⟩
  · cases h

theorem T23f_no_skip (skipped len err : Nat) : Server.skipEarly false skipped len err = none := by
  simp [Server.skipEarly]

/-- **T25b — the HelloRetryRequest as sent (§4.2.3, §4.2.4).** "a HelloRetryRequest has the
same format as a ServerHello message, ... the special value [random] ... SHA-256 of
"HelloRetryRequest""; it carries supported_versions and key_share (the selected group only).
Proved (by definition): `helloRetryRequest` is legacy_version 0x0303 ‖ `hrrRandom` ‖ the echoed
session id ‖ the cipher suite `suite` (`Server.accept` passes `pickSuite` of the first
ClientHello, and requires the second ClientHello to lead to the same one, `checkRetrySuite`,
T51) ‖ compression 0 ‖ supported_versions = 0x0304, key_share = `group`. -/
theorem T25b_hello_retry (sid : ByteArray) (g suite : Nat) :
    helloRetryRequest sid g suite =
      Record.hsMsg 2 (be16 0x0303 ++ hrrRandom ++ vec8 sid ++ be16 suite ++
        u8 0 ++ vec16 (ext 43 (be16 0x0304) ++ ext 51 (be16 g))) := rfl

theorem alertBody_fields (a : Nat) (ha : a < 256) :
    (alertBody a).size = 2 ∧ rd8 (alertBody a) 0 = (if a = 0 ∨ a = 90 then 1 else 2) ∧
      rd8 (alertBody a) 1 = a := by
  refine ⟨by simp [alertBody, ByteArray.size_append], ?_, ?_⟩
  · unfold alertBody
    rw [rd8_append_left _ _ 0 (by simp)]
    exact rd8_u8 _ (by split <;> omega)
  · unfold alertBody
    have := byteAt_append_right (u8 (if a = 0 ∨ a = 90 then 1 else 2)) (u8 a) 0
    simp only [u8_size, Nat.add_zero] at this
    simp only [rd8, this]
    exact rd8_u8 a ha

/-- **T27 — the alerts LeanTLS sends (§6, §6.2, §4.7.2).** "Upon transmission or receipt of a
fatal alert message, both parties MUST immediately close the connection." "A client that
receives a CertificateRequest message without having sent the "post_handshake_auth" extension
MUST send an "unexpected_message" fatal alert." "alerts ... are encrypted as specified by the
current connection state."

Proved: the alert body for description `a` is two bytes, level fatal (2) for every description
but the closure alerts close_notify and user_canceled (warning, 1), then `a`; `alertRecord none a` (used only before the sender has
keys) is the plaintext record `21 ‖ 0x0303 ‖ 2 ‖ body`; `alertRecord (some d) a` is sealed
(T7b); the read path sends an alert exactly for the errors it detects (`readOutcome_alert`); and
a post-handshake CertificateRequest (13) is `unexpected_message` for the client (T20), which
`handlePost` sends sealed under the application key before failing (`markFailed_alert`, T33). Which alert each
handshake error sends is the code the pure step returns (`helloStep`: T12–T14, `flightStep`:
T15–T18, `checkHsCCS`: T8); the engine sends it with `clientAbort`/`sFail` → `markFailed` (T33: one sealed record once keys are installed). -/
theorem T27_alerts (a : Nat) (ha : a < 256) (body rest : ByteArray) :
    ((alertBody a).size = 2 ∧ rd8 (alertBody a) 0 = (if a = 0 ∨ a = 90 then 1 else 2) ∧
      rd8 (alertBody a) 1 = a) ∧
    alertRecord none a = some (if a = 90 then plainAlert a ++ plainAlert 0 else plainAlert a, none) ∧
    plainAlert a = u8 21 ++ be16 0x0303 ++ be16 2 ++ alertBody a ∧
    postHandshake true 13 body rest = .fatal 10 ∧
    readOutcome (.fatal a) = .fail s!"TLS: {alertName a}" (some a) :=
  ⟨alertBody_fields a ha, rfl, rfl, by simp [postHandshake], rfl⟩


/-! ## T28–T34: whole connections in the model (Spec/IOModel, IOPaths, IOHandshake) -/

open Model in
/-- **T28 — one engine; the binaries run it; nothing persists between connections.**
The client and server IO operations are the engine programs interpreted with socket effects;
`Model.run` is the same interpreter with pure effects. Each handshake starts from the empty state
(`setSt {}`), so whatever state a world holds before, the run is the same (§4: a connection's
keys and state are its own). -/
theorem T28_engine (c : Conn) (sc : Server.Conn) (data : ByteArray) (req : Bool) (p : Prog α) (w : World)
    (host : String) (roots : List X509.Cert) (ins : Bool) (ms total : Nat) (su : List Nat) (s : St)
    (pick : Option String → List Server.Identity) :
    c.write data = (writeOp data).interp c.effects ∧ c.keyUpdate req = (keyUpdateOp req).interp c.effects ∧
    sc.write data = (writeOp data).interp sc.effects ∧ sc.keyUpdate req = (keyUpdateOp req).interp sc.effects ∧
    sc.close = closeOp.interp sc.effects ∧
    run p w = ((p.interp modelEffects).run w).run ∧
    run (clientConnect host roots ins ms total su) { w with st := s } = run (clientConnect host roots ins ms total su) w ∧
    run (Server.serverAccept pick ms) { w with st := s } = run (Server.serverAccept pick ms) w :=
  ⟨rfl, rfl, rfl, rfl, rfl, run_eq_interp p w,
   by rw [clientConnect_eq, run_setSt_bind, run_setSt_bind],
   by rw [show Server.serverAccept pick ms = (Eng.setSt {} >>= fun _ => _) from rfl, run_setSt_bind, run_setSt_bind]⟩

open Model in
/-- **T29 — the client's flights** (§4.2.2, §4.2.4, §4.3.2, §4.3.8). "the client MUST send a
ClientHello when it first connects"; after a HelloRetryRequest "the client MUST send the same
ClientHello without modification, except as follows: If a "key_share" extension was supplied in
the HelloRetryRequest, replacing the list of shares with a list containing a single KeyShareEntry
from the indicated group ... Including a "cookie" extension if one was provided".
Proved for every input stream and tape: the first output is the ClientHello (random, session id,
key from the tape); `clientHello1` passes the same random and session id on after an HRR; the
second ClientHello is preceded by the compatibility CCS and carries the same random and session id,
the cookie and one share for the HRR group. -/
theorem T29_flights (host : String) (roots : List X509.Cert) (ins : Bool) (ms total : Nat) (su : List Nat) (w : World)
    (dl : Int) (random sid ch : ByteArray) (share : ByteArray × (ByteArray → Option ByteArray))
    (sh1 : ServerHello) (body1 : ByteArray) (g : Nat) (cookie : Option ByteArray) :
    (∃ rest ds, (run (clientConnect host roots ins ms total su) w).2.out =
      w.out ++ chRecord true (clientHello (seg w.tape w.pos 32) (seg w.tape (w.pos + 32) 32)
        (GROUP_X25519, (keyShare GROUP_X25519 (seg w.tape (w.pos + 32 + 32) 32)).1) host none su) :: rest ∧
      (run (clientConnect host roots ins ms total su) w).2.draws =
        w.draws ++ [(w.pos, 32), (w.pos + 32, 32), (w.pos + 32 + 32, 32)] ++ ds) ∧
    (∃ rest, (run (clientRetry host roots ins ms dl random sid ch share sh1 body1 g cookie su) w).2.out =
      w.out ++ ccsRecord :: chRecord false (clientHello random sid
        (if g = GROUP_X25519 then (GROUP_X25519, share.1) else (g, (keyShare g (seg w.tape w.pos 32)).1))
        host cookie su) :: rest) :=
  ⟨clientConnect_first host roots ins ms total su w,
   clientRetry_sends host roots ins ms dl random sid ch share sh1 body1 g cookie su w⟩

open Model in
/-- **T30 — fresh randomness** (§4.2.2 "32 bytes generated by a secure random number generator",
§4.2.3, §4.3.8, Appendix C.1). The random tape is an input of the model: every run draws
consecutive segments of it, exactly the lengths asked for, pairwise disjoint and never reused, and
a run's result does not depend on tape bytes before the current position (`run_tape_local`). That
the tape is uniformly random is the trusted `IO.getRandomBytes` (README). -/
theorem T30_random (p : Prog α) (w : World) (t : Nat → UInt8) (ht : ∀ i, w.pos ≤ i → t i = w.tape i) :
    (∃ ds, (run p w).2.draws = w.draws ++ ds ∧ (∀ x ∈ ds, w.pos ≤ x.1 ∧ x.1 + x.2 ≤ (run p w).2.pos) ∧
      ds.Pairwise (fun x y => x.1 + x.2 ≤ y.1)) ∧
    (run p { w with tape := t }).1 = (run p w).1 :=
  ⟨run_draws_fresh p w, (run_tape_local p w t ht).1⟩

open Model in
/-- **T31 — keys and sequence numbers over whole connections** (§5.3: "a separate 64-bit
sequence number ... incremented after reading or writing each record ... The first record
transmitted under a particular traffic key MUST use sequence number 0"; §4.5.4, §7.2; mutation
M7). `SealInv pre`: everything sent after `pre` is, epoch by epoch, the records of successive
traffic secrets numbered 0, 1, 2, … without gap or repeat, and the stored sending direction is the
next number of the current epoch. Every post-handshake operation (write, read with its KeyUpdate
answers and alerts, KeyUpdate, close) preserves it. The client handshake ends by sending its last
flight (`clientFinalFlight`: an empty Certificate if the server sent a CertificateRequest, T42,
then Finished) protected under the client handshake secret from sequence number 0 — without a
CertificateRequest exactly one record, the Finished, number 0 — and then installs the application
secrets at sequence number 0 (`clientKeys_ok`), so nothing is sent under application keys before
the Finished. -/
theorem T31_seal_inv (pre data : ByteArray) (req t : Bool) (ms : Nat) (total : Option Nat)
    (host roots ins dl g so tr sc sh shb) (w w' : World) (info : ClientInfo) (hf : w.st.failed = false)
    (h : run (clientKeys host roots ins ms dl g so tr sc sh shb) w = (.ok info, w')) :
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
      w'.st.rd = Dir.ofSecret (appSecrets (handshakeSecrets shared (tr ++ hsMsg 2 shb)).master a.f.transcript).2 (suiteKeyLen sh.cipherSuite) :=
  ⟨⟨writeOp_pres pre data, keyUpdateOp_pres pre req, closeOp_pres pre, readOp_pres pre t ms total⟩,
   clientKeys_ok host roots ins ms dl g so tr sc sh shb w w' info hf h⟩

open Model in
/-- **T32 — KeyUpdate** (§4.7.3: "If the request_update field is set to "update_requested", then
the receiver MUST send a KeyUpdate of its own with request_update set to "update_not_requested"
prior to sending its next Application Data record"; §7.2). Sending: one KeyUpdate record under the
old key, then the next generation from sequence number 0. Receiving: the receive direction moves
to the next generation; if asked, one KeyUpdate (not requested) under the old sending key, then the
sending direction moves; otherwise nothing is sent. `handlePost` runs exactly this for a KeyUpdate. -/
theorem T32_key_update (req : Bool) (sec : ByteArray) (kl : Nat) (n : Nat) (w : World) (hf : w.st.failed = false)
    (hwr : w.st.wr = some (dirAt sec kl n)) (hn : n < keyRecordLimit) (hku : w.st.kuSent < maxKeyUpdates)
    (t : Bool) (k : Nat) (body rest : ByteArray)
    (hp : parseHs w.st.hsbuf = some (24, body, rest)) (hk : postHandshake t 24 body rest = .keyUpdate req) :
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
      run (onKeyUpdate req >>= fun _ => handlePost t k) { w with st := { w.st with hsbuf := rest } } :=
  ⟨keyUpdateOp_sends req sec kl n w hf hwr hn hku, onKeyUpdate_spec req sec kl n w hf hwr hn,
   handlePost_keyUpdate t k w body rest req hp hk⟩

open Model in
/-- **T33 — alerts, close, failure, end of data, deadlines** (§6: alerts "are encrypted as
specified by the current connection state"; §6.1 "Each party MUST send a "close_notify" alert
before closing its write side of the connection, unless it has already sent some error alert";
§6.2 "Upon transmission or receipt of a fatal alert message, both parties MUST immediately close
the connection"; §6.1 "Any data received after a closure alert has been received MUST be ignored").
An alert is exactly one 2-byte record sealed under the current key; close sends exactly
close_notify unless the connection failed; after a failure nothing is sent; `read` reports
end-of-data only after close_notify (then returns it at once without receiving). The client's
handshake and reads have deadlines: every receive is right after a clock reading before the
deadline and waits at most until it; past the deadline nothing is received and the handshake fails. -/
theorem T33_deadline (a : Nat) (sec : ByteArray) (kl : Nat) (n : Nat) (w : World) (hf : w.st.failed = false)
    (hwr : w.st.wr = some (dirAt sec kl n)) (hn : n < keyRecordLimit) (ha : a ≠ 90) (data : ByteArray) (req t : Bool) (ms : Nat)
    (total : Option Nat) (dl : Option Int) (host : String) (roots : List X509.Cert) (ins : Bool) (su : List Nat) (d : Int)
    (p : Prog α) (hg : Good (some d) none p) (hc : ∀ i, w.ticks ≤ i → d ≤ w.clock i) :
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
    (run p w).2.recvs = w.recvs := by
  refine ⟨markFailed_alert a sec kl n w hf hwr hn ha, closeOp_sends sec kl n w hf hwr hn, fun w hw => ?_,
    readLoop_eod t ms dl, fun k w h1 h2 => readLoop_after_close t ms dl k w h1 h2,
    clientStart_good host roots ins ms su none, hg.run_no_recv w hc (by simp)⟩
  have := failed_silent w hw data req t ms total
  exact ⟨this.1, this.2.1, this.2.2.1, this.2.2.2.1⟩

open Model in
/-- **T34 — every record sent is well-formed** (§5.1: "The length MUST NOT exceed 2^14 bytes",
content types 20–23, legacy_record_version 0x0303 except possibly the first ClientHello; §5.2:
TLSCiphertext length at most 2^14 + 256; "Handshake messages MUST NOT ... zero-length fragments";
§5.1 legacy_record_version "MUST be ignored"). Every byte string the client handshake, the server
handshake and every connection operation sends, on every path, is a sequence of such records
(including the second ClientHello with any cookie: `plainRecords` fragments it). The record reader
gives the same result whatever the version bytes are. -/
theorem T34_records (host : String) (roots : List X509.Cert) (ins : Bool) (ms total : Nat) (su : List Nat)
    (pick : Option String → List Server.Identity) (data : ByteArray) (req t : Bool) (tot : Option Nat)
    (p : Prog α) (dl : Option Int) (l : Option Int) (hp : Good dl l p) (w : World)
    (ty n : Nat) (v v' frag rest : ByteArray) (hty : ty < 256) (hv : v.size = 2)
    (hv' : v'.size = 2) (hf : frag.size = n) (hn : n < 65536) :
    Good none none (clientConnect host roots ins ms total su) ∧ Good none none (Server.serverAccept pick ms) ∧
    Good none none (writeOp data) ∧ Good none none (readOp t ms tot) ∧
    Good none none (keyUpdateOp req) ∧ Good none none closeOp ∧
    (∃ new, (run p w).2.out = w.out ++ new ∧ ∀ b ∈ new, Wire b) ∧
    (takeRecord (u8 ty ++ v ++ be16 n ++ frag ++ rest)).map
        (fun p => (p.1.map fun r => (r.1, r.2.2), p.1.toBool, if p.1.toBool then p.2 else .empty)) =
      (takeRecord (u8 ty ++ v' ++ be16 n ++ frag ++ rest)).map
        (fun p => (p.1.map fun r => (r.1, r.2.2), p.1.toBool, if p.1.toBool then p.2 else .empty)) :=
  ⟨clientConnect_good _ _ _ _ _ _ _, serverAccept_good _ _ _, writeOp_good _ _, readOp_good _ _ _ _,
   keyUpdateOp_good _ _, closeOp_good _, hp.run_out w, takeRecord_version ty n v v' frag rest hty hv hv' hf hn⟩

/-! ## TLS_AES_128_GCM_SHA256 (RFC 9846 §9.1, §5.2, §5.3, Appendix B.4; FIPS 197; SP 800-38D) -/

/-- **T49 — AES-128 (FIPS 197), the block cipher of TLS_AES_128_GCM_SHA256 (§9.1, Appendix B.4).**
"A TLS-compliant application MUST implement the TLS_AES_128_GCM_SHA256 [GCM] cipher suite".

Proved: the S-box is the affine map of FIPS 197 §5.1.1 applied to the multiplicative inverse in
GF(2^8) (`ginv`, which is the inverse: `a • ginv a = 1` for every non-zero byte, `ginv 0 = 0`);
the Boolean circuit the compiled code evaluates instead (`@[csimp] sbox_eq_sboxCT`; no table,
no branch) is that S-box at every byte, and so is the branch-free `xtimeCT` for `xtime`; the MixColumns constants `xtime`, `xtime ⊕ id` are multiplication by `{02}`, `{03}`; the
cipher maps every input to one 16-byte block; and the FIPS 197 Appendix A.1, B and C.1 vectors
hold (evaluated by the kernel on the specification functions). -/
theorem T49_aes (b : UInt8) :
    AES.sbox b = AES.affine (AES.ginv b) ∧ AES.sboxCT b = AES.sbox b ∧
    AES.xtimeCT b = AES.xtime b ∧
    (b ≠ 0 → AES.gmul b (AES.ginv b) = 1) ∧ AES.ginv 0 = 0 ∧
    AES.xtime b = AES.gmul b 2 ∧ (AES.xtime b ^^^ b) = AES.gmul b 3 ∧
    (∀ k x, (AES.encrypt k x).size = 16) ∧
    AES.encrypt (ofHex "2b7e151628aed2a6abf7158809cf4f3c") (ofHex "3243f6a8885a308d313198a2e0370734") =
      ofHex "3925841d02dc09fbdc118597196a0b32" ∧
    AES.encrypt (ofHex "000102030405060708090a0b0c0d0e0f") (ofHex "00112233445566778899aabbccddeeff") =
      ofHex "69c4e0d86a7b0430d8cdb78070b4c55a" :=
  ⟨rfl, (AES.sbox_eq_sboxCT_at b).symm, (AES.xtime_eq_xtimeCT_at b).symm, AES.ginv_mul b, AES.ginv_zero, (AES.xtime_eq_gmul b).1,
    (AES.xtime_eq_gmul b).2, AES.encrypt_size, Spec.AESGCM.aes128_appB, Spec.AESGCM.aes128_appC1⟩

/-- **T50 — AES-128-GCM as the record layer's AEAD (§5.2, Appendix B.4; SP 800-38D).**
"AEAD algorithms take as input a single key, a nonce, a plaintext, and "additional data" to be
included in the authentication check" ... "If the decryption fails, the receiver MUST terminate
the connection with a "bad_record_mac" alert."

Proved, for every 16-byte key (the key length the key schedule derives for
TLS_AES_128_GCM_SHA256, T52), nonce, additional data and message:
* the compiled GF(2^128) multiplication (`@[csimp] gfmul_eq_gfmulFast`) is Algorithm 1;
* `AEAD.sealMsg` is GCM-AE's `C ‖ T` (Algorithm 4, 128-bit tag) and `AEAD.openMsg` is GCM-AD
  (Algorithm 5) on `C ‖ T`: the plaintext exactly when `T` equals the tag recomputed from `C` and
  the additional data (compared with `ctEq`, which scans every byte), `none` otherwise;
* opening what was sealed returns it; GCM-AD inverts GCM-AE;
* for a given ciphertext and additional data exactly one 16-byte tag is accepted, the recomputed
  one: a changed tag, or a ciphertext or header whose recomputed tag differs, is refused (and
  `openChecked` then answers `bad_record_mac`, T4);
* with a 96-bit nonce (every record nonce: 12-byte IV, T1/T2a) the pre-counter block is
  `nonce ‖ 0^31 ‖ 1`;
* McGrew–Viega test case 4 (partial block, 20 bytes of additional data) holds, evaluated by the
  kernel on the specification. -/
theorem T50_gcm (k n a m c : ByteArray) (hk : k.size = 16) :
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
       ofHex "5bc94fbc3221a5db94fae95ae7121a47") := by
  refine ⟨GCM.gfmulFast_eq, AEAD.sealMsg_gcm k n a m hk, AEAD.openMsg_gcm k n a c hk,
    AEAD.openMsg_sealMsg k n a m, GCM.decrypt_encrypt k n a m, fun t ht => ?_,
    fun hn => by simp [GCM.j0, hn], Spec.AESGCM.gcm_tc4⟩
  have hs : (c ++ t).size = c.size + 16 := by simp [ByteArray.size_append, ht]
  have hc : (c ++ t).extract 0 c.size = c := ByteArray.extract_append_eq_left rfl
  have hct : (c ++ t).extract c.size (c.size + 16) = t :=
    ByteArray.extract_append_eq_right rfl (by omega)
  rw [AEAD.openMsg_gcm k n a _ hk, hs, if_neg (by omega), Nat.add_sub_cancel, hc, hct]
  unfold GCM.decrypt
  split <;> simp_all

/-- **T51 — cipher suite negotiation with both suites (§4.2.1, §4.2.2, §4.2.3, §4.2.4, §9.1).**
"A client which receives a cipher suite that was not offered MUST abort the handshake with an
"illegal_parameter" alert." "If the list contains cipher suites that the server does not
recognize, support, or wish to use, the server MUST ignore those cipher suites and process the
remaining ones as usual." "Servers MUST ensure that they negotiate the same cipher suite when
receiving a conformant updated ClientHello".

Proved:
* client: what `connect` offers (`offeredSuites cfg`, sent in `clientHelloBody`, T22) contains only
  TLS_CHACHA20_POLY1305_SHA256 and TLS_AES_128_GCM_SHA256; by default both, ChaCha20-Poly1305
  first; configured with only AES-128-GCM it offers only that; `helloStep` proceeds only with a
  suite from the list it is given (`connect` gives it the offered list), and the key length used
  from then on is `suiteKeyLen` of that suite: 16 bytes for AES-128-GCM, 32 for ChaCha20-Poly1305;
* server: `pickSuite` (the suite `Server.accept` puts in its ServerHello and HelloRetryRequest)
  is one the client offered — ChaCha20-Poly1305 whenever offered, otherwise AES-128-GCM; it
  depends only on the client's suite list, and only on the supported suites in it (others are
  ignored); with no supported suite, a ClientHello that passes `checkClientHello` and offers TLS
  1.3 gets `handshake_failure` (40); after a HelloRetryRequest for `suite`, `checkRetrySuite`
  accepts the second ClientHello only if it leads to the same suite. -/
theorem T51_suites (cfg suites : List Nat) (sid : ByteArray) (g : Nat) (hrr : Option ServerHello)
    (sh : ServerHello) (ch ch' : ClientHello) (scheme suite : Nat) :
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
    (checkRetrySuite suite ch = none ↔ pickSuite ch = some suite) := by
  refine ⟨fun s hs => offeredSuites_supported cfg s hs, rfl, rfl,
    fun h => (T12_serverHello_accepted sid g hrr sh suites h).2.2.2.2.2.1, rfl, rfl,
    pickSuite_some ch, fun hf => ?_, fun hc hv hno => ?_, ?_⟩
  · have congr : ∀ (l : List Nat) (p q : Nat → Bool), (∀ s ∈ l, p s = q s) → l.find? p = l.find? q := by
      intro l p q h
      induction l with
      | nil => rfl
      | cons a t ih =>
        simp only [List.find?_cons]
        rw [h a (by simp), ih (fun s hs => h s (by simp [hs]))]
    have key : ∀ c : ClientHello, pickSuite c =
        supportedSuites.find? (fun s => (c.suites.filter (· ∈ supportedSuites)).contains s) :=
      fun c => congr _ _ _ (fun s hs => by simp [List.mem_filter, hs])
    rw [key ch, key ch', hf]
  · have hp : pickSuite ch = none := (pickSuite_none ch).2 hno
    unfold serverChoice
    rw [hc]
    unfold negotiate
    simp [hv, hp]
  · unfold checkRetrySuite
    split <;> simp_all

/-- **T52 — the record layer with either suite (§5.2, §5.3, §5.5, §7.3, Appendix B.4).**
"[sender_write_key = HKDF-Expand-Label(Secret, "key", "", key_length)]"; "An AEAD algorithm used
in TLS 1.3 MUST NOT produce an expansion greater than 255 octets"; "the first record transmitted
under a particular traffic key MUST use sequence number 0".

Proved: a direction made for suite `suite` (`Dir.ofSecret sec (suiteKeyLen suite)`, what
`connect` and `Server.accept` build for the handshake and application keys) has a key of
`suiteKeyLen suite` bytes (16 for AES-128-GCM, 32 for ChaCha20-Poly1305), a 12-byte IV and
sequence number 0, and `Dir.next` (every KeyUpdate) keeps the key length, so the suite. Every
record `Dir.seal` produces under a 16-byte key is the header followed by GCM-AE's `C ‖ T` of
`content ‖ type` with the record nonce as IV and the header as additional data; under a 32-byte
key it is ChaCha20 and the Poly1305 tag. For both, the AEAD adds exactly 16 bytes and a sealed
record opens through `openChecked` (what `Dir.open` runs) to exactly the content and type. All of
T1–T9 are stated for every key, hence hold for both suites. -/
theorem T52_record (sec : ByteArray) (suite : Nat) (d d' : Dir) (ty : UInt8) (c r : ByteArray)
    (h : d.seal ty c = some (r, d')) :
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
      openChecked d.keys.key d.keys.iv d.seq (r.extract 0 5) (r.extract 5 r.size) = .ok (c, ty)) := by
  obtain ⟨_, hr, _, _, _⟩ := T2_seal d ty c r d' h
  refine ⟨by simp [Dir.ofSecret, trafficKeys], by simp [Dir.ofSecret, trafficKeys], rfl,
    by simp [Dir.next, Dir.ofSecret, trafficKeys], rfl,
    by simp [Dir.next, Dir.ofSecret, trafficKeys], fun hk => ?_, fun hk => ?_,
    AEAD.sealMsg_size, fun hty hc hne => ?_⟩
  · rw [hr, sealRecord_eq, AEAD.sealMsg_gcm _ _ _ _ hk]
  · rw [hr, sealRecord_eq, AEAD.sealMsg_chacha _ _ _ _ (by omega)]
  · subst hr
    exact openChecked_sealRecord _ _ _ ty hty c hc hne

/-! ## Operation traces of the secret-handling code (side channels; review finding G6)

Not RFC 9846 sentences. Model: `LeanTLS.Leak`. Each function below is written once over a monad
with a `tick` operation; the binaries run it in `Id` (no events; `X.f = Id.run (X.fM ...)` is
the definition, restated as `rfl`), the theorems run it in `Leak.Rec`, which records every
event. **Constant trace** = the recorded sequence of operations and memory indices is the same
for every value of the secret inputs. The model does not see the cost of an operation itself
(GMP `Nat` arithmetic depends on operand sizes; branches inside an operation counted as one
event, such as the exceptional cases of `EC.Curve.add`); it is not a statement about time. -/

/-- **T59 — the AEADs and the tag comparison.** The record tag comparison (`ctEq`), Poly1305,
the AES-128 cipher and key schedule (the S-box is the circuit `sboxCT`: no table read at a
secret index, T49), GCM's keystream and GHASH (masked selections, no branch on `H` or the data)
have traces that depend on lengths only. -/
theorem T59_aead_trace (a b a' b' key key' msg msg' w w' x x' icb icb' : ByteArray) (h h' n : Nat) :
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
      Leak.trace (GCM.ghashM (m := Leak.Rec) h x) = Leak.trace (GCM.ghashM (m := Leak.Rec) h' x')) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, fun ha hb => ?_, fun hm => ?_, ?_, AES.keyExpansion_trace key key',
    ?_, fun hx => ?_⟩
  · rw [ctEq_trace, ctEq_trace, ha, hb]
  · rw [Poly1305.macFast_trace, Poly1305.macFast_trace, hm]
  · rw [AES.cipher_trace, AES.cipher_trace]
  · rw [GCM.keystream_trace, GCM.keystream_trace]
  · rw [GCM.ghash_trace, GCM.ghash_trace, hx]

/-- **T60 — elliptic-curve secrets (the `Nat` reference code).** The X25519 ladder `ladderXZ` and
`smulFixed` (the reference for P-256 key generation, ECDH and the ECDSA nonce multiplication,
`Sign.ecdsaSign_def`) have the same trace for every scalar and point. The binaries now run
fixed-width digit versions proved equal to these (T86–T92, `Requirements/CT.lean`). The
variable-time `smul` (used only on public scalars, in signature verification) does not: `2`
and `3`, of the same bit length, differ. -/
theorem T60_ecc_trace (c : EC.Curve) (k u k' u' : Nat) (pt pt' : EC.Curve.Jac) :
    X25519.ladderXZ k u = Id.run (X25519.ladderXZM k u) ∧
    c.smulFixed k pt = Id.run (c.smulFixedM k pt) ∧ c.smul k pt = Id.run (c.smulM k pt) ∧
    Leak.trace (X25519.ladderXZM (m := Leak.Rec) k u) =
      Leak.trace (X25519.ladderXZM (m := Leak.Rec) k' u') ∧
    Leak.trace (c.smulFixedM (m := Leak.Rec) k pt) = Leak.trace (c.smulFixedM (m := Leak.Rec) k' pt') ∧
    Leak.trace (c.smulM (m := Leak.Rec) 2 pt) ≠ Leak.trace (c.smulM (m := Leak.Rec) 3 pt) :=
  ⟨rfl, rfl, rfl, X25519.ladderXZ_trace_eq k u k' u', c.smulFixed_trace_eq k k' pt pt',
    c.smul_not_constant_trace pt⟩

/-- **T61 — RSA private exponentiation.** Both private exponentiations of RSA-PSS signing
(`Sign.blindedPow`) use `RSA.powModCT` — square, multiply and arithmetic select for every bit of
`d` — whose trace is the same for every base, modulus and exponent of the same bit length; it is
modular exponentiation, and blinded signing still returns `m ^ d mod n`. -/
theorem T61_rsa_trace (b e m b' e' m' n d x u : Nat) :
    RSA.powModCT b e m = Id.run (RSA.powModCTM b e m) ∧ RSA.powModCT b e m = b ^ e % m ∧
    (Nat.log2 e = Nat.log2 e' →
      Leak.trace (RSA.powModCTM (μ := Leak.Rec) b e m) =
        Leak.trace (RSA.powModCTM (μ := Leak.Rec) b' e' m')) ∧
    Sign.blindedPow n d x u = (let t := RSA.powModCT u d n
      match Sign.modInv t n with
      | some ti => if t * ti % n == 1 then RSA.powModCT (u * x % n) d n * ti % n
          else RSA.powModCT x d n
      | none => RSA.powModCT x d n) ∧
    Sign.blindedPow n d x u = x ^ d % n :=
  ⟨rfl, RSA.powModCT_eq_pow b e m, RSA.powModCT_trace_eq b e m b' e' m', rfl,
    (Sign.blindedPow_eq n d x u).trans (RSA.powMod_eq x d n)⟩

/-! ## Signature primitives: SHA-2 (FIPS 180-4), RSA verification (RFC 8017) (T62–T63) -/

/-- **T62 — SHA-256, SHA-384 and SHA-512 are FIPS 180-4's (FIPS 180-4 §5, §6.2, §6.4, §6.5).**
"SHA-256 … SHA-384 … SHA-512 … the final hash value H(N) is the message digest" (FIPS 180-4
§6.2.2, §6.4.2, §6.5). Proved: for every message `m`, `SHA256.hash`, `SHA512.hash384` and
`SHA512.hash512` (what HMAC/HKDF, the transcript hash and every signature check call) return the
octets of the specification in `Spec.SHA2Spec`, written from FIPS 180-4 independently of the
code (padding §5.1, parsing §5.2, functions §4.1.2/§4.1.3, schedule and rounds §6.2.2/§6.4.2,
SHA-384 truncation §6.5). The round constants and initial hash values are not copied: the spec
computes them from their definition (fractional parts of square / cube roots of the first 80
primes, integer root proved correct by `iroot_spec`), and the code's tables are checked against
that by the kernel (`K_eq`, `K512_eq`, `H0_eq`, `H512_eq`, `H384_eq`). Messages longer than
`2^61` octets are outside FIPS 180-4; there the spec takes the length field mod `2^64` / `2^128`
as the code does. -/
theorem T62_sha2 (m : ByteArray) :
    (SHA256.hash m).data.toList = Spec.SHA2.sha256 m.data.toList ∧
    (SHA512.hash384 m).data.toList = Spec.SHA2.sha384 m.data.toList ∧
    (SHA512.hash512 m).data.toList = Spec.SHA2.sha512 m.data.toList :=
  ⟨Spec.SHA2Props.sha256_eq m, Spec.SHA2Props.sha384_eq m, Spec.SHA2Props.sha512_eq m⟩

/-- **T63 — RSA signature verification is RFC 8017's (§8.1.2, §8.2.2, §9.1, §9.2, §B.2.1).**
RSASSA-PKCS1-V1_5-VERIFY: "1. Length checking: If the length of the signature S is not k
octets, output 'invalid signature' … 2. RSA verification: … m = RSAVP1 ((n, e), s) … EM =
I2OSP (m, k) … 3. EMSA-PKCS1-v1_5 encoding … 4. Compare the encoded message EM and the second
encoded message EM'. If they are the same, output 'valid signature'". RSASSA-PSS-VERIFY:
"… EM = I2OSP (m, emLen) … Result = EMSA-PSS-VERIFY (M, EM, modBits - 1)". Proved, for every
public key, hash, message and signature (no hypotheses): `RSA.verifyPkcs1` accepts exactly the
signatures that RSASSA-PKCS1-V1_5-VERIFY calls valid (`PKCS1.Pkcs1Valid`, with RSAVP1 as
`s < n ∧ m = s^e mod n` and the DigestInfo built by the DER encoder, so the code's fixed prefixes
are proved: `digestInfoPrefix_eq`); `RSA.verifyPssSalt` accepts exactly the signatures `S` of
`k` octets with `OS2IP(S) < n` such that `I2OSP(S^e mod n, ⌈(modBits−1)/8⌉)` is
EMSA-PSS-ENCODE(M, modBits − 1) for some salt of `sLen` octets (`PKCS1.PssValid`). The RFC's
step-by-step EMSA-PSS-VERIFY (`PKCS1.emsaPssVerify`, incl. the salt-length, trailer `0xbc`,
top-bits and `PS ‖ 0x01` checks and MGF1) is what the code computes (`emsaPssVerify_eq`), and it
accepts exactly those encodings (`emsaPssVerify_iff`). Hashes are T62's specification.
Not covered: the hash input-length limits (§9.1.1 step 1) and MGF1's `maskLen ≤ 2^32·hLen`
(§B.2.1 step 1); masks here are shorter than the modulus. -/
theorem T63_rsa_verify (pk : RSA.PublicKey) (h : RSA.Hash) (sLen : Nat) (msg sig : ByteArray) :
    (RSA.verifyPkcs1 pk h msg sig = true ↔
      Spec.PKCS1.Pkcs1Valid pk.n pk.e (Spec.RSAProps.hashAlg h) msg.data.toList sig.data.toList) ∧
    (RSA.verifyPssSalt pk h sLen msg sig = true ↔
      Spec.PKCS1.PssValid pk.n pk.e (Spec.RSAProps.hashAlg h) sLen msg.data.toList sig.data.toList) :=
  ⟨Spec.RSAProps.verifyPkcs1_iff pk h msg sig, Spec.RSAProps.verifyPssSalt_iff pk h sLen msg sig⟩

/-- **T64 — ECDSA verification on P-256, P-384 and P-521 (SEC 1 §4.1.4, FIPS 186-5 §6.4.2,
SEC 1 §2.2.1, §2.3.3–2.3.4, RFC 5480 §2.2, RFC 3279 §2.2.3).** "1. If r and s are not both
integers in the interval [1, n − 1], output 'invalid' … 2. Use the hash function … H = Hash(M)
… 3. Derive an integer e from H … 4. Compute: u1 = e·s⁻¹ mod n and u2 = r·s⁻¹ mod n.
5. Compute: R = (xR, yR) = u1G + u2QU. If R = O, output 'invalid'. … 7. Set v = xR mod n.
8. Compare v and r — if v = r, output 'valid'" (SEC 1 §4.1.4). Proved, for every key, hash,
message and signature: `EC.verifyDer` on each curve accepts exactly when the key octets are
`04 ‖ X ‖ Y` (SEC 1 §2.3.3, `len` octets each) of an affine point on the curve with coordinates
below `p` (SEC 1 §3.2.2.1 partial validation; cofactor 1), the signature octets are the DER
`ECDSA-Sig-Value ::= SEQUENCE { r INTEGER, s INTEGER }` (RFC 3279 §2.2.3, through the proved DER
decoder; no BER, no trailing bytes), and `CurveSpec.Verify` holds on the digest. The
specification (`LeanTLS.Curve.Spec`) is written from SEC 1 independently of the code: the field is
`Fin p`, the group law is SEC 1 §2.2.1 in affine coordinates, `smul` is binary double-and-add,
`e` is the leftmost `⌈log₂ n⌉` bits of the hash, `w = s⁻¹ mod n`. The code's Jacobian
arithmetic, scalar multiplication and `toAffine` are proved to compute it (`double_rep`,
`add_rep`, `smul_rep`, `toAffine_rep`); `p`, `n` of P-256 and P-384 and `p` of P-521 are proved
prime by kernel-checked Pratt certificates (`Curve.Primes`). This library does not import
Mathlib, so two facts are outside it: the associativity of the group law (used only to identify
binary scalar multiplication with repeated addition, `smul_eq_smulRep`; not needed for the
statements here, which use the binary definition, SEC 1 §3.2's own) and, for P-521, the
primality of the order `n` (the hypothesis `Fermat EC.P521.n` below). Both are proved in the
proof-only library `LeanTLSMath` (T80, T81), where `P521.verifyDer_P521'` states P-521
verification with no hypothesis. -/
theorem T64_ecdsa (pub : ByteArray) (h : RSA.Hash) (msg sig : ByteArray) :
    (EC.verifyDer EC.P256 pub h msg sig = true ↔
      X509.EcdsaValid CurveSpec.P256 32 pub sig (X509.hashOf h msg)) ∧
    (EC.verifyDer EC.P384 pub h msg sig = true ↔
      X509.EcdsaValid CurveSpec.P384 48 pub sig (X509.hashOf h msg)) ∧
    (Pratt.Fermat EC.P521.n →
      (EC.verifyDer EC.P521 pub h msg sig = true ↔
        X509.EcdsaValid CurveSpec.P521 66 pub sig (X509.hashOf h msg))) := by
  refine ⟨?_, ?_, fun hn => ?_⟩
  · rw [Curve.verifyDer_P256, X509.octets_digest]; exact Iff.rfl
  · rw [Curve.verifyDer_P384, X509.octets_digest]; exact Iff.rfl
  · rw [Curve.verifyDer_P521 hn, X509.octets_digest]; exact Iff.rfl

/-! ## PEM, base64 and private keys (T65, T67) -/

/-- **T65 — PEM bundles and base64 (RFC 7468 §2–3, §5.2; RFC 4648 §4).**
"Data is encoded as described in Section 4 of [RFC4648]" (RFC 7468 §2); "the encapsulation
boundaries … `-----BEGIN` label `-----` … `-----END` label `-----` … labels must match" and the
strict form: base64 in lines of exactly 64 characters, the last one shorter (§3,
`stricttextualmsg`); "Implementations … MUST ignore … explanatory text" outside the boundaries
(§5.2). Proved, with no hypotheses: base64 decoding (`Pem.decode`) accepts exactly the
canonical padded encodings of RFC 4648 §4 (`Spec.Pem.encode`, written from the RFC: alphabet
Table 1, `=` padding, zero unused bits): no whitespace, no `=` before the end, no non-zero pad
bits. The bundle parser used by `X509.pemCertsE` / `pemCerts` (trust stores, `Identity.ofPem`)
and by `Sign.pemBlocks` / `parsePrivateKeyPem` accepts a file exactly when its lines (cut at LF,
one final CR dropped from each; `splitLF_spec`, `stripCR_spec`) are explanatory text lines that
do not contain `-----` and well-formed blocks (BEGIN and END lines with the same RFC 7468 label,
no whitespace on them, non-empty contents in 64-character lines), and returns the contents of
the `CERTIFICATE` blocks in file order. A damaged block, an END with another label, a boundary
line with trailing whitespace, or a stray `-----` line makes the whole file invalid
(`TrustStore.load` reports it); nothing is skipped. Deviations: explanatory text is allowed
between blocks (§5.2; macOS's `/etc/ssl/cert.pem` has an `openssl x509 -text` dump before
every certificate) but never containing `-----`; bare CR line endings and the RFC 1421
`Proc-Type` headers are refused. -/
theorem T65_pem (pem : String) (ds : List ByteArray) :
    (∀ s b : List UInt8, Pem.decode s = some b ↔ s = Spec.Pem.encode b) ∧
    (X509.pemCertsE pem = .ok ds ↔
      ∃ segs : List Spec.Pem.Seg, (∀ x ∈ segs, x.WF) ∧
        (Pem.splitLF pem.toUTF8.toList).map Pem.stripCR = segs.flatMap Spec.Pem.Seg.lines ∧
        ds = ((Spec.Pem.blocksOf segs).filter (·.1 == "CERTIFICATE".toUTF8.toList)).map
          fun p => ⟨p.2.toArray⟩) ∧
    Spec.Pem.joinLF (Pem.splitLF pem.toUTF8.toList) = pem.toUTF8.toList :=
  ⟨Spec.Pem.decode_iff, X509.pemCertsE_iff pem ds, (Spec.Pem.splitLF_spec _).1⟩

/-- **T67 — private keys (RFC 8017 A.1.2, RFC 5915 §3, RFC 5208 §5 / RFC 5958 §2).**
"RSAPrivateKey ::= SEQUENCE { version Version, modulus INTEGER, publicExponent INTEGER,
privateExponent INTEGER, prime1 INTEGER, prime2 INTEGER, … }" (RFC 8017 A.1.2);
"ECPrivateKey ::= SEQUENCE { version INTEGER { ecPrivkeyVer1(1) }, privateKey OCTET STRING,
parameters [0] ECParameters {{ NamedCurve }} OPTIONAL, publicKey [1] BIT STRING OPTIONAL }"
(RFC 5915 §3); "PrivateKeyInfo ::= SEQUENCE { version Version, privateKeyAlgorithm …,
privateKey PrivateKey, attributes [0] IMPLICIT Attributes OPTIONAL }" (RFC 5208 §5). Proved:
the server's key loaders read keys only through the proved DER decoder. An accepted PKCS#1 key
is the DER encoding (X.690, no trailing octets) of a two-prime `RSAPrivateKey` whose
`(n, e, d, p, q)` is the key, with `p ≠ q` and CRT values that agree with `d`, `p`, `q`
(`crtOk`: `dP = d mod (p−1)`, `dQ = d mod (q−1)`, `q·qInv ≡ 1 (mod p)`, `0 < qInv < p`); an
accepted SEC 1 key is the DER encoding of an `ECPrivateKey` with a 32-octet private key, curve
P-256 or absent, held as those octets (`PrivKey.ec`, never a `Nat` at run time), scalar = their
big-endian value, public point `d·G` (`KeyOk`), and an embedded public key, if any, equal to it; an
accepted PKCS#8 key is the DER encoding of a `PrivateKeyInfo` (version 0 or 1, no attributes,
no `[1] publicKey`) for `rsaEncryption` with NULL parameters or `id-ecPublicKey` with
`secp256r1`, whose inner key is accepted as above; a PEM key file is valid strict PEM (T65)
with exactly one private-key block. Every loaded key is a consistent key pair
(`PrivKey.KeyOk`). Not covered: multi-prime RSA keys and encrypted keys are refused; primality
of `p`, `q` is not checked (no certificate can be computed at load time; T83 states what it is
needed for, and T104 what holds without it). -/
theorem T67_private_keys (b : ByteArray) (pem : String) (k : Sign.PrivKey) :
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
      bs.filterMap (fun p => Sign.keyOfBlock p.1 ⟨p.2.toArray⟩) = [.ok k]) :=
  ⟨Sign.parseRsa_ok b k, Sign.parseSec1_ok b k, Sign.parsePkcs8_ok b k,
    Sign.parsePrivateKeyPem_ok pem k⟩

/-- **T66 — distinguished-name matching and name constraints along the path (RFC 5280 §7.1,
§6.1.3 (b),(c), §4.2.1.10).** "Two distinguished names DN1 and DN2 match if they have the same
number of RDNs, for each RDN in DN1 there is a matching RDN in DN2, and the matching RDNs appear
in the same order in both DNs." "(b) If permitted_subtrees is not NULL, verify that the subject
name is within the permitted_subtrees for X.500 distinguished names, and verify that each of the
alternative names in the subjectAltName extension (critical or non-critical) is within the
permitted_subtrees for that name type. (c) … is not within the excluded_subtrees". Proved: the
code's name comparison is `Der.NameMatch` (`nameMatch_iff`), a strict subset of §7.1 (see
`LeanTLS.Der.NameMatch`: SET OF order inside an RDN is ignored, `rdnMatch_perm`;
PrintableString/UTF8String values compared after ASCII case folding and space folding, no
Unicode normalisation; other values octet for octet; every name matches itself,
`nameMatch_refl`). Chaining uses it: each issuer's subject name matches the issuer name of the
certificate it signs (`IssuerValid.name`, `Anchored`). Name constraints of every CA in an
accepted path hold for every certificate below it, intermediates included, and those of the
signing trust anchor for the whole path (`validate_nc`). Subject DNs never violate a
constraint, because a constraint of a form other than dNSName/iPAddress rejects the CA (so the
directoryName and rfc822Name checks of (b),(c) have nothing to check). Self-issued
intermediates are checked too (stricter than the RFC). -/
theorem T66_names (roots : List X509.Cert) (chain : List ByteArray) (host : String) (now : Int)
    (leaf : X509.Cert) (h : X509.validate roots chain host now = .ok leaf) :
    (∀ n₁ n₂ : Der.Name, Der.nameMatch n₁ n₂ = true ↔ Der.NameMatch n₁ n₂) ∧
    ∃ ints : List X509.Cert, X509.PathUp roots now leaf [] leaf 0 ints ∧
      ∀ (k : Nat) (hk : k < ints.length), ∀ x ∈ (ints.take k).reverse ++ [leaf],
        X509.NcOk ints[k] x :=
  ⟨Der.nameMatch_iff, X509.validate_nc roots chain host now leaf h⟩

/-- **T68 — every certificate signature path building accepts is a valid signature (RFC 5280
§6.1.3 (a)(1), RFC 8017 §8.1.2, §8.2.2, SEC 1 §4.1.4, RFC 4055 §5, RFC 5758 §3.2).** "(a) Verify
the basic certificate information. The certificate MUST satisfy each of the following: (1) The
signature on the certificate can be verified using working_public_key_algorithm, the
working_public_key, and the working_public_key_parameters." Proved: `X509.signedBy` (the only
signature check of path building, T40) accepts a certificate only when, for the issuer's key,
the signature value over the to-be-signed octets is a valid RSASSA-PSS (T63), RSASSA-PKCS1-v1_5
(T63, with the hash its OID names) or ECDSA P-256/P-384/P-521 (T64, with the hash its OID
names) signature, over the FIPS 180-4 hash (T62). For P-521 the statement holds under the
primality of its order (T64). -/
theorem T68_cert_signatures (c : X509.Cert) (k : X509.PubKey) (h : X509.signedBy c k = true) :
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
          X509.EcdsaValid CurveSpec.P521 66 pt c.signature (X509.hashOf hh c.tbs))))) :=
  X509.signedBy_sound h

end LeanTLS.Requirements
