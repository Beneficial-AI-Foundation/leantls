import LeanTLS.AEAD
/-!
# TLS 1.3 record layer (RFC 8446 §5) and handshake framing (§4)

Proved here:
* `parseInner_inner`   — inner-plaintext decoding inverts encoding, for any amount of zero padding
* `openRecord_sealRecord` — a protected record decrypts to exactly the content and type sealed
* `parseHs_hsMsg`      — handshake message framing round-trips, leaving trailing bytes untouched
-/
namespace LeanTLS.Record

/-! ## byte-level helper lemmas -/

theorem byteAt_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    byteAt (a ++ b) i = byteAt a i := by
  have h' : i < (a ++ b).data.size := by
    show i < (a ++ b).size; rw [ByteArray.size_append]; omega
  rw [byteAt_eq _ _ h', byteAt_eq _ _ h]
  simp [ByteArray.data_append, Array.getElem_append_left h]

theorem byteAt_append_right (a b : ByteArray) (i : Nat) :
    byteAt (a ++ b) (a.size + i) = byteAt b i := by
  simp only [byteAt_eq_getD, ByteArray.data_append, Array.getD_eq_getD_getElem?]
  rw [Array.getElem?_append_right (by simp [ByteArray.size_data])]
  simp [ByteArray.size_data]

theorem byteAt_zeros (n i : Nat) : byteAt (zeros n) i = 0 := by
  unfold zeros
  simp [byteAt_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
  split <;> rfl

/-! ## inner plaintext: `content ‖ type ‖ 0…0` -/

def single (x : UInt8) : ByteArray := ⟨#[x]⟩

@[simp] theorem single_size (x : UInt8) : (single x).size = 1 := rfl

theorem byteAt_single (x : UInt8) : byteAt (single x) 0 = x := rfl

def inner (content : ByteArray) (ty : UInt8) (padLen : Nat := 0) : ByteArray :=
  content ++ single ty ++ zeros padLen

/-- Index of the last non-zero byte among the first `n`. -/
def lastNZ (b : ByteArray) : Nat → Option Nat
  | 0 => none
  | i + 1 => if byteAt b i ≠ 0 then some i else lastNZ b i

def parseInner (b : ByteArray) : Option (ByteArray × UInt8) :=
  match lastNZ b b.size with
  | none => none
  | some i => some (b.extract 0 i, byteAt b i)

theorem lastNZ_skip_zeros (b : ByteArray) (m k : Nat)
    (hz : ∀ j, j < k → byteAt b (m + j) = 0) : lastNZ b (m + k) = lastNZ b m := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← Nat.add_assoc]
    simp only [lastNZ, hz k (by omega), ne_eq, not_true_eq_false, ite_false]
    exact ih (fun j hj => hz j (by omega))

/-- **Inner plaintext round-trip** (any non-zero content type, any padding length). -/
theorem parseInner_inner (c : ByteArray) (ty : UInt8) (hty : ty ≠ 0) (k : Nat) :
    parseInner (inner c ty k) = some (c, ty) := by
  have hsz : (inner c ty k).size = (c.size + 1) + k := by
    simp [inner, ByteArray.size_append]
  have hty' : byteAt (inner c ty k) c.size = ty := by
    unfold inner
    rw [byteAt_append_left _ _ _ (by simp [ByteArray.size_append])]
    have := byteAt_append_right c (single ty) 0
    rw [Nat.add_zero] at this
    rw [this]; rfl
  have hz : ∀ j, j < k → byteAt (inner c ty k) ((c.size + 1) + j) = 0 := by
    intro j _
    unfold inner
    have h1 : (c ++ single ty).size = c.size + 1 := by simp [ByteArray.size_append]
    rw [← h1, byteAt_append_right, byteAt_zeros]
  unfold parseInner
  rw [hsz, lastNZ_skip_zeros _ _ _ hz]
  simp only [lastNZ, hty', ne_eq, hty, not_false_eq_true, ite_true]
  congr 2
  unfold inner
  rw [ByteArray.append_assoc]
  exact ByteArray.extract_append_eq_left rfl

/-! ## protected records -/

/-- Per-record nonce: `iv XOR be96(seq)` (RFC 8446 §5.3). -/
def nonce (iv : ByteArray) (seq : Nat) : ByteArray := xorWith iv (beN 12 seq)

def header (len : Nat) : ByteArray := u8 23 ++ be16 0x0303 ++ be16 len

@[simp] theorem header_size (n : Nat) : (header n).size = 5 := by
  simp [header, ByteArray.size_append]

/-- Encrypt one record: `header ‖ AEAD(inner)`; the header is the AEAD's associated data. -/
def sealRecord (key iv : ByteArray) (seq : Nat) (ty : UInt8) (content : ByteArray) : ByteArray :=
  let pt := inner content ty
  let hdr := header (pt.size + 16)
  hdr ++ AEAD.sealMsg key (nonce iv seq) hdr pt

/-- Decrypt one record given its 5-byte header and body. -/
def openRecord (key iv : ByteArray) (seq : Nat) (hdr body : ByteArray) : Option (ByteArray × UInt8) :=
  (AEAD.openMsg key (nonce iv seq) hdr body).bind parseInner

/-- **Record round-trip**: splitting a sealed record at the header and opening it with the
    same key, IV and sequence number yields the original content and content type. -/
theorem openRecord_sealRecord (key iv : ByteArray) (seq : Nat) (ty : UInt8) (hty : ty ≠ 0)
    (c : ByteArray) :
    let r := sealRecord key iv seq ty c
    openRecord key iv seq (r.extract 0 5) (r.extract 5 r.size) = some (c, ty) := by
  simp only [sealRecord]
  rw [ByteArray.extract_append_eq_left (by simp),
      ByteArray.extract_append_eq_right (by simp) (by simp [ByteArray.size_append])]
  simp only [openRecord, AEAD.openMsg_sealMsg, Option.bind_some]
  exact parseInner_inner c ty hty 0

/-! ## handshake framing: `type ‖ be24 len ‖ body` -/

def hsMsg (ty : Nat) (body : ByteArray) : ByteArray := u8 ty ++ be24 body.size ++ body

/-- Split one complete handshake message off the front of `buf`:
    `(type, body, rest)`, or `none` if `buf` does not yet hold a whole message. -/
def parseHs (buf : ByteArray) : Option (Nat × ByteArray × ByteArray) :=
  if buf.size < 4 then none else
  let len := rd24 buf 1
  if buf.size < 4 + len then none else
  some (rd8 buf 0, buf.extract 4 (4 + len), buf.extract (4 + len) buf.size)

theorem byteAt_append_ge (a b : ByteArray) (j : Nat) (h : a.size ≤ j) :
    byteAt (a ++ b) j = byteAt b (j - a.size) := by
  have := byteAt_append_right a b (j - a.size)
  rwa [Nat.add_sub_cancel' h] at this

theorem rd8_append_left (a b : ByteArray) (i : Nat) (h : i < a.size) :
    rd8 (a ++ b) i = rd8 a i := by
  simp [rd8, byteAt_append_left a b i h]

/-- **Handshake framing round-trip.** -/
theorem parseHs_hsMsg (ty : Nat) (hty : ty < 256) (body rest : ByteArray)
    (hlen : body.size < 16777216) :
    parseHs (hsMsg ty body ++ rest) = some (ty, body, rest) := by
  have hhdr : (u8 ty ++ be24 body.size).size = 4 := by simp [ByteArray.size_append]
  have hsz : (hsMsg ty body ++ rest).size = 4 + body.size + rest.size := by
    simp [hsMsg, ByteArray.size_append]
  have hlen' : rd24 (hsMsg ty body ++ rest) 1 = body.size := by
    have target := rd24_be24 _ hlen
    simp only [rd24, rd8, hsMsg, ByteArray.append_assoc] at target ⊢
    rw [byteAt_append_ge _ _ 1 (by simp), byteAt_append_ge _ _ 2 (by simp),
      byteAt_append_ge _ _ 3 (by simp)]
    simp only [u8_size]
    rw [byteAt_append_left _ _ 0 (by simp), byteAt_append_left _ _ 1 (by simp),
      byteAt_append_left _ _ 2 (by simp)]
    exact target
  have hty' : rd8 (hsMsg ty body ++ rest) 0 = ty := by
    simp only [hsMsg]
    rw [ByteArray.append_assoc, ByteArray.append_assoc, rd8_append_left _ _ 0 (by simp)]
    exact rd8_u8 ty hty
  unfold parseHs
  rw [hsz, hlen', ite_eq_right (by omega), ite_eq_right (by omega), hty']
  have hb : (hsMsg ty body ++ rest).extract 4 (4 + body.size) = body := by
    simp only [hsMsg]
    have := ByteArray.extract_append_size_add' (a := u8 ty ++ be24 body.size) (b := body ++ rest)
      (i := 0) (j := body.size) hhdr.symm
    rw [Nat.add_zero] at this
    rw [ByteArray.append_assoc, this]
    exact ByteArray.extract_append_eq_left rfl
  have hr : (hsMsg ty body ++ rest).extract (4 + body.size) (4 + body.size + rest.size) = rest :=
    ByteArray.extract_append_eq_right (by simp [hsMsg, ByteArray.size_append])
      (by simp [hsMsg, ByteArray.size_append])
  rw [hb, hr]

/-! ## RFC 8446 §5.3: the per-record nonce -/

theorem byteAt_beN (n x i : Nat) (h : i < n) :
    byteAt (beN n x) i = (x / 256 ^ (n - 1 - i)).toUInt8 := by
  have h' : i < (beN n x).data.size := by show i < (beN n x).size; simp [h]
  rw [byteAt_eq _ _ h']
  simp [beN]

@[simp] theorem nonce_size (iv : ByteArray) (seq : Nat) : (nonce iv seq).size = iv.size := by
  simp [nonce]

/-- For a 64-bit sequence number, `beN 12 seq` is the RFC's "64-bit sequence number in network
    byte order, padded to the left with zeros to iv_length". -/
theorem beN12_eq_pad (seq : Nat) (hs : seq < 2 ^ 64) : beN 12 seq = zeros 4 ++ beN 8 seq := by
  apply ext_byteAt _ _ (by simp [ByteArray.size_append])
  intro i hi
  simp only [beN_size] at hi
  rw [byteAt_beN 12 seq i hi]
  by_cases h4 : i < 4
  · rw [byteAt_append_left _ _ _ (by simp; omega), byteAt_zeros]
    have hp : (2 : Nat) ^ 64 ≤ 256 ^ (12 - 1 - i) := by
      have : (2 : Nat) ^ 64 = 256 ^ 8 := by decide
      rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.div_eq_of_lt (by omega)]; rfl
  · rw [byteAt_append_ge _ _ _ (by simp; omega), zeros_size, byteAt_beN 8 seq (i - 4) (by omega),
      show 8 - 1 - (i - 4) = 12 - 1 - i by omega]

/-- **§5.3 nonce construction**: for a 12-byte `iv` and a 64-bit sequence number, the per-record
    nonce is `iv XOR (0x00000000 ‖ be64(seq))`. -/
theorem nonce_eq_rfc (iv : ByteArray) (seq : Nat) (hs : seq < 2 ^ 64) :
    nonce iv seq = xorWith iv (zeros 4 ++ beN 8 seq) := by
  rw [nonce, beN12_eq_pad seq hs]

/-- Base-256 digits determine a number below `256^n`. -/
theorem digits_inj : ∀ (n x y : Nat), x < 256 ^ n → y < 256 ^ n →
    (∀ i, i < n → x / 256 ^ i % 256 = y / 256 ^ i % 256) → x = y
  | 0, x, y, hx, hy, _ => by simp only [Nat.pow_zero] at hx hy; omega
  | n + 1, x, y, hx, hy, h => by
    have h0 := h 0 (by omega)
    simp only [Nat.pow_zero, Nat.div_one] at h0
    rw [Nat.pow_succ] at hx hy
    have hq : x / 256 = y / 256 := by
      apply digits_inj n
      · rw [Nat.div_lt_iff_lt_mul (by decide)]; exact hx
      · rw [Nat.div_lt_iff_lt_mul (by decide)]; exact hy
      · intro i hi
        have := h (i + 1) (by omega)
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← Nat.pow_succ']
        exact this
    omega

/-- `beN n` is injective below `256^n`. -/
theorem beN_inj (n x y : Nat) (hx : x < 256 ^ n) (hy : y < 256 ^ n) (h : beN n x = beN n y) :
    x = y := by
  apply digits_inj n x y hx hy
  intro i hi
  have e := congrArg (fun b => (byteAt b (n - 1 - i)).toNat) h
  simp only [byteAt_beN n _ _ (by omega : n - 1 - i < n),
    show n - 1 - (n - 1 - i) = i by omega] at e
  simpa using e

/-- **No nonce reuse (§5.3)**: with a 12-byte IV, distinct 64-bit sequence numbers give distinct
    nonces. (Statement as proposed by the independent review's `nonce_injective`.) -/
theorem nonce_injective (iv : ByteArray) (hiv : iv.size = 12) (s t : Nat) (hs : s < 2 ^ 64)
    (ht : t < 2 ^ 64) (h : nonce iv s = nonce iv t) : s = t := by
  have hb : beN 12 s = beN 12 t := by
    apply ext_byteAt _ _ (by simp)
    intro i hi
    simp only [beN_size] at hi
    have e := congrArg (fun b => byteAt b i) h
    simp only [nonce] at e
    rw [byteAt_xorWith iv _ i (by omega), byteAt_xorWith iv _ i (by omega)] at e
    exact (UInt8.xor_right_inj _).mp e
  have h96 : (2 : Nat) ^ 64 ≤ 256 ^ 12 := by decide
  exact beN_inj 12 s t (by omega) (by omega) hb

/-! ## RFC 8446 §5.1, §5.2, §5.4: limits and checked decryption -/

/-- §5.1: largest `TLSPlaintext.length` (2^14). -/
def maxPlaintextLen : Nat := 16384
/-- §5.2: largest `TLSCiphertext.length` (2^14 + 256). -/
def maxCiphertextLen : Nat := 16384 + 256

/-- Largest length field for a received record of outer type `ty`: protected records
    (outer type `application_data` = 23) may be 2^14 + 256 bytes, all others 2^14. -/
def maxRecordLen (ty : Nat) : Nat := if ty = 23 then maxCiphertextLen else maxPlaintextLen

/-- Length check on a received record header: `some 22` (`record_overflow`) when too long.
    Both connection loops (`LeanTLS.readRecord`, `Server.readRecord`) call this on every header. -/
def checkRecordLen (ty len : Nat) : Option Nat :=
  if len ≤ maxRecordLen ty then none else some 22

theorem checkRecordLen_none (ty len : Nat) : checkRecordLen ty len = none ↔ len ≤ maxRecordLen ty := by
  unfold checkRecordLen; split <;> simp_all

/-- §5: an unprotected `change_cipher_spec` record may be dropped only if it is the single byte
    0x01; anything else is `unexpected_message`. -/
def isCompatCCS (body : ByteArray) : Bool := body.size == 1 && byteAt body 0 == 1

theorem isCompatCCS_iff (b : ByteArray) : isCompatCCS b = true ↔ b.size = 1 ∧ byteAt b 0 = 1 := by
  simp [isCompatCCS]

/-- §5.1: an unprotected handshake or alert record must not be empty (`unexpected_message`). -/
def checkPlainFragment (ty : Nat) (body : ByteArray) : Option Nat :=
  if (ty = 21 ∨ ty = 22) ∧ body.size = 0 then some 10 else none

/-- An alert record carries exactly one 2-byte alert (§5.1, §6): `(level, description)`. -/
def parseAlert (c : ByteArray) : Option (Nat × Nat) :=
  if c.size = 2 then some (rd8 c 0, rd8 c 1) else none

theorem lastNZ_some (b : ByteArray) (n i : Nat) (h : lastNZ b n = some i) :
    i < n ∧ byteAt b i ≠ 0 ∧ ∀ j, i < j → j < n → byteAt b j = 0 := by
  induction n with
  | zero => simp [lastNZ] at h
  | succ n ih =>
    simp only [lastNZ] at h
    split at h
    · rename_i hb
      cases h
      exact ⟨by omega, hb, fun j h1 h2 => by omega⟩
    · rename_i hz
      obtain ⟨h1, h2, h3⟩ := ih h
      refine ⟨by omega, h2, fun j hj1 hj2 => ?_⟩
      by_cases hjn : j = n
      · subst hjn; simpa using hz
      · exact h3 j hj1 (by omega)

/-- **§5.4 inner plaintext**: whatever `parseInner` returns, the content type is the last
    non-zero byte, the content is everything before it, and everything after it is zero padding. -/
theorem parseInner_some (b c : ByteArray) (ty : UInt8) (h : parseInner b = some (c, ty)) :
    ∃ i, i < b.size ∧ c = b.extract 0 i ∧ ty = byteAt b i ∧ ty ≠ 0 ∧
      ∀ j, i < j → j < b.size → byteAt b j = 0 := by
  unfold parseInner at h
  split at h
  · cases h
  · rename_i i hi
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := lastNZ_some b b.size i hi
    exact ⟨i, h1, rfl, rfl, h2, h3⟩

/-- **§5.4**: a plaintext with no non-zero byte has no content type. -/
theorem parseInner_allzero (b : ByteArray) (hz : ∀ j, j < b.size → byteAt b j = 0) :
    parseInner b = none := by
  have := lastNZ_skip_zeros b 0 b.size (fun j hj => by rw [Nat.zero_add]; exact hz j hj)
  rw [Nat.zero_add] at this
  unfold parseInner
  rw [this]
  rfl

/-- Decrypt and check one protected record (RFC 8446 §5.2, §5.4):
    * AEAD failure → `bad_record_mac` (20), nothing released;
    * TLSInnerPlaintext longer than 2^14 + 1 → `record_overflow` (22);
    * no non-zero byte (no content type) → `unexpected_message` (10);
    * an empty handshake or alert content → `unexpected_message` (10).
    Both connection loops decrypt every protected record through this (via `Dir.open`). -/
def openChecked (key iv : ByteArray) (seq : Nat) (hdr body : ByteArray) :
    Except Nat (ByteArray × UInt8) :=
  match AEAD.openMsg key (nonce iv seq) hdr body with
  | none => .error 20
  | some pt =>
    if pt.size > maxPlaintextLen + 1 then .error 22 else
    match parseInner pt with
    | none => .error 10
    | some (c, ty) => if (ty = 21 ∨ ty = 22) ∧ c.size = 0 then .error 10 else .ok (c, ty)

theorem openChecked_ok (key iv : ByteArray) (seq : Nat) (hdr body c : ByteArray) (ty : UInt8)
    (h : openChecked key iv seq hdr body = .ok (c, ty)) :
    ∃ pt, AEAD.openMsg key (nonce iv seq) hdr body = some pt ∧ pt.size ≤ maxPlaintextLen + 1 ∧
      parseInner pt = some (c, ty) ∧ ty ≠ 0 ∧ c.size ≤ maxPlaintextLen ∧
      ((ty = 21 ∨ ty = 22) → c.size ≠ 0) := by
  unfold openChecked at h
  split at h
  · cases h
  · rename_i pt hpt
    split at h
    · cases h
    · rename_i hsz
      split at h
      · cases h
      · rename_i c' ty' hp
        split at h
        · cases h
        · rename_i hz
          simp only [Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨i, hi, hc, _, hne, _⟩ := parseInner_some _ _ _ hp
          simp only [maxPlaintextLen] at hsz ⊢
          refine ⟨pt, hpt, by omega, hp, hne, ?_, fun hh h0 => hz ⟨hh, h0⟩⟩
          rw [hc, ByteArray.size_extract]; omega

theorem openChecked_badMac (key iv : ByteArray) (seq : Nat) (hdr body : ByteArray)
    (h : AEAD.openMsg key (nonce iv seq) hdr body = none) :
    openChecked key iv seq hdr body = .error 20 := by
  unfold openChecked; rw [h]

theorem openChecked_allzero (key iv : ByteArray) (seq : Nat) (hdr body pt : ByteArray)
    (h : AEAD.openMsg key (nonce iv seq) hdr body = some pt) (hs : pt.size ≤ maxPlaintextLen + 1)
    (hz : ∀ j, j < pt.size → byteAt pt j = 0) :
    openChecked key iv seq hdr body = .error 10 := by
  have hs' : ¬ pt.size > maxPlaintextLen + 1 := by omega
  simp [openChecked, h, hs', parseInner_allzero pt hz]

theorem openChecked_overflow (key iv : ByteArray) (seq : Nat) (hdr body pt : ByteArray)
    (h : AEAD.openMsg key (nonce iv seq) hdr body = some pt) (hs : pt.size > maxPlaintextLen + 1) :
    openChecked key iv seq hdr body = .error 22 := by
  simp [openChecked, h, hs]

theorem sealRecord_eq (key iv : ByteArray) (seq : Nat) (ty : UInt8) (c : ByteArray) :
    sealRecord key iv seq ty c =
      header (c.size + 17) ++ AEAD.sealMsg key (nonce iv seq) (header (c.size + 17)) (inner c ty 0) := by
  have : (inner c ty).size + 16 = c.size + 17 := by simp [inner, ByteArray.size_append]
  simp only [sealRecord, this]

/-- Checked round trip: a record sealed with an allowed content length opens to exactly the
    content and type, through the checks the connection code uses. -/
theorem openChecked_sealRecord (key iv : ByteArray) (seq : Nat) (ty : UInt8) (hty : ty ≠ 0)
    (c : ByteArray) (hc : c.size ≤ maxPlaintextLen) (hne : (ty = 21 ∨ ty = 22) → c.size ≠ 0) :
    let r := sealRecord key iv seq ty c
    openChecked key iv seq (r.extract 0 5) (r.extract 5 r.size) = .ok (c, ty) := by
  simp only [sealRecord]
  rw [ByteArray.extract_append_eq_left (by simp),
      ByteArray.extract_append_eq_right (by simp) (by simp [ByteArray.size_append])]
  unfold openChecked
  have hsz : (inner c ty).size = c.size + 1 := by simp [inner, ByteArray.size_append]
  simp only [maxPlaintextLen] at hc
  have h1 : ¬ (inner c ty).size > 16384 + 1 := by omega
  have h2 : ¬ ((ty = 21 ∨ ty = 22) ∧ c.size = 0) := fun h => hne h.1 h.2
  simp only [AEAD.openMsg_sealMsg, maxPlaintextLen, h1, ↓reduceIte, parseInner_inner c ty hty 0, h2]

end LeanTLS.Record
