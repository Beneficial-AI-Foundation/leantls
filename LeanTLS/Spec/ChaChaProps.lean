import LeanTLS.Spec.ChaChaSpec
import LeanTLS.AEAD
import LeanTLS.Spec.SHA2Props
/-!
# ChaCha20, Poly1305 and ChaCha20-Poly1305 compute RFC 8439

For every input:
* `block_eq`: `ChaCha20.block` is §2.3's `chacha20_block`;
* `encrypt_eq`: `ChaCha20.encrypt` is §2.4's `chacha20_encrypt` (the counter wraps modulo `2^32`
  in both);
* `mac_eq`: `Poly1305.mac` is §2.5's `poly1305_mac` (and the compiled `Poly1305.macFast`, by
  `Poly1305.macFast_eq`);
* `sealMsg_eq`, `openMsg_eq`: the record layer's AEAD with a 32-byte key (`AEAD.sealMsg`,
  `AEAD.openMsg`) is §2.8's `chacha20_aead_encrypt` / decryption.
-/
namespace LeanTLS.Spec.ChaChaProps
open LeanTLS LeanTLS.Spec.ChaCha

/-- A byte array as an octet string. -/
abbrev toL (b : ByteArray) : Octets := b.data.toList

theorem toL_append (a b : ByteArray) : toL (a ++ b) = toL a ++ toL b := SHA2Props.append_toList a b

theorem getD_toL (b : ByteArray) (i : Nat) : (toL b).getD i 0 = byteAt b i := by
  rw [SHA2Props.byteAt_octet]; rfl

theorem toL_ofFn (n : Nat) (f : Fin n → UInt8) : toL ⟨Array.ofFn f⟩ = List.ofFn f := by
  simp [toL]

theorem toL_xorWith (a b : ByteArray) :
    toL (xorWith a b) = List.ofFn fun i : Fin a.size => byteAt a i ^^^ byteAt b i := by
  simp [xorWith, toL]

/-! ## Words -/

theorem or_shl (x y k : Nat) (h : x < 2 ^ k) : x ||| y <<< k = x + y * 2 ^ k := by
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h, Nat.shiftLeft_eq, Nat.add_comm]

theorem rot_nat (x k : Nat) (hx : x < 2 ^ 32) (hk : k ≤ 32) :
    x * 2 ^ k % 2 ^ 32 ||| x / 2 ^ (32 - k) = x * 2 ^ k % 2 ^ 32 + x / 2 ^ (32 - k) := by
  have e : 2 ^ 32 = 2 ^ (32 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
  have hm : x * 2 ^ k % 2 ^ 32 = x % 2 ^ (32 - k) * 2 ^ k := by rw [e, Nat.mul_mod_mul_right]
  have hlt : x / 2 ^ (32 - k) < 2 ^ k := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← e]; exact hx
  have h := or_shl (x / 2 ^ (32 - k)) (x % 2 ^ (32 - k)) k hlt
  rw [Nat.shiftLeft_eq] at h
  rw [hm, Nat.or_comm, h, Nat.add_comm]

/-- The code's rotation is §2.1's `<<<`. -/
theorem rotl_toNat (x m : UInt32) (h0 : 0 < m.toNat) (h1 : m.toNat < 32)
    (h2 : (32 - m).toNat = 32 - m.toNat) :
    (ChaCha20.rotl x m).toNat = rotl x.toNat m.toNat := by
  unfold ChaCha20.rotl rotl W
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt32.toNat_shiftRight, h2,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt (show 32 - m.toNat < 32 by omega), Nat.shiftLeft_eq,
    Nat.shiftRight_eq_div_pow]
  exact rot_nat _ _ x.toNat_lt (by omega)

theorem add_toNat (a b : UInt32) : (a + b).toNat = add a.toNat b.toNat := by
  rw [UInt32.toNat_add]; rfl

theorem xor_toNat (a b : UInt32) : (a ^^^ b).toNat = xor a.toNat b.toNat := by
  rw [UInt32.toNat_xor]; rfl

/-! ## The state -/

/-- The code's array of 16 words represents the specification's state. -/
def Rel (a : Array UInt32) (s : State) : Prop := a.size = 16 ∧ ∀ i, i < 16 → (a[i]!).toNat = s i

theorem get_set (a : Array UInt32) (i j : Nat) (v : UInt32) (hj : j < a.size) :
    (a.set! i v)[j]! = if i = j then v else a[j]! := by
  have hj' : j < (a.set! i v).size := by simp [hj]
  rw [getElem!_pos (a.set! i v) j hj', getElem!_pos a j hj]
  simp only [Array.set!, Array.getElem_setIfInBounds]
  split <;> simp_all

theorem rel_set {a : Array UInt32} {s : State} (h : Rel a s) {i : Nat} (hi : i < 16) (v : UInt32)
    (w : Nat) (hv : v.toNat = w) : Rel (a.set! i v) (upd s i w) := by
  refine ⟨by simp [h.1], fun j hj => ?_⟩
  rw [get_set a i j v (by rw [h.1]; exact hj)]
  simp only [upd]
  by_cases e : j = i
  · subst e; simp [hv]
  · rw [if_neg (Ne.symm e), if_neg e]; exact h.2 j hj

/-- One "`a += b`" step of the code and of the specification. -/
def stepA (s : Array UInt32) (i j : Nat) : Array UInt32 := s.set! i (s[i]! + s[j]!)
/-- One "`d ^= a; d <<<= m`" step of the code. -/
def stepR (s : Array UInt32) (i j : Nat) (m : UInt32) : Array UInt32 :=
  s.set! i (ChaCha20.rotl (s[i]! ^^^ s[j]!) m)
def specA (s : State) (i j : Nat) : State := upd s i (add (s i) (s j))
def specR (s : State) (i j m : Nat) : State := upd s i (rotl (xor (s i) (s j)) m)

theorem qr_eq (s : Array UInt32) (a b c d : Nat) : ChaCha20.qr s a b c d =
    stepR (stepA (stepR (stepA (stepR (stepA (stepR (stepA s a b) d a 16) c d) b c 12) a b) d a 8)
      c d) b c 7 := by
  simp only [ChaCha20.qr, stepR, stepA, Id.run, pure]

theorem quarterRound_eq (s : State) (a b c d : Nat) : quarterRound s a b c d =
    specR (specA (specR (specA (specR (specA (specR (specA s a b) d a 16) c d) b c 12) a b) d a 8)
      c d) b c 7 := rfl

theorem rel_add {a : Array UInt32} {s : State} (h : Rel a s) {i j : Nat} (hi : i < 16) (hj : j < 16) :
    Rel (stepA a i j) (specA s i j) :=
  rel_set h hi _ _ (by rw [add_toNat, h.2 i hi, h.2 j hj])

theorem rel_rot {a : Array UInt32} {s : State} (h : Rel a s) {i j : Nat} (hi : i < 16) (hj : j < 16)
    (m : UInt32) (h0 : 0 < m.toNat) (h1 : m.toNat < 32) (h2 : (32 - m).toNat = 32 - m.toNat) :
    Rel (stepR a i j m) (specR s i j m.toNat) :=
  rel_set h hi _ _ (by rw [rotl_toNat _ m h0 h1 h2, xor_toNat, h.2 i hi, h.2 j hj])

theorem rel_qr {a : Array UInt32} {s : State} (h : Rel a s) {x y z w : Nat} (hx : x < 16)
    (hy : y < 16) (hz : z < 16) (hw : w < 16) :
    Rel (ChaCha20.qr a x y z w) (quarterRound s x y z w) := by
  rw [qr_eq, quarterRound_eq]
  exact rel_rot (rel_add (rel_rot (rel_add (rel_rot (rel_add (rel_rot (rel_add h hx hy) hw hx 16
    (by decide) (by decide) (by decide)) hz hw) hy hz 12 (by decide) (by decide) (by decide))
    hx hy) hw hx 8 (by decide) (by decide) (by decide)) hz hw) hy hz 7 (by decide) (by decide)
    (by decide)

/-- The code's double round. -/
def innerI (s : Array UInt32) : Array UInt32 :=
  ChaCha20.qr (ChaCha20.qr (ChaCha20.qr (ChaCha20.qr (ChaCha20.qr (ChaCha20.qr (ChaCha20.qr
    (ChaCha20.qr s 0 4 8 12) 1 5 9 13) 2 6 10 14) 3 7 11 15) 0 5 10 15) 1 6 11 12) 2 7 8 13) 3 4 9 14

theorem innerBlock_eq (s : State) : innerBlock s =
    quarterRound (quarterRound (quarterRound (quarterRound (quarterRound (quarterRound
      (quarterRound (quarterRound s 0 4 8 12) 1 5 9 13) 2 6 10 14) 3 7 11 15) 0 5 10 15) 1 6 11 12)
      2 7 8 13) 3 4 9 14 := rfl

theorem rel_inner {a : Array UInt32} {s : State} (h : Rel a s) : Rel (innerI a) (innerBlock s) := by
  rw [innerBlock_eq]
  exact rel_qr (rel_qr (rel_qr (rel_qr (rel_qr (rel_qr (rel_qr (rel_qr h
    (x := 0) (y := 4) (z := 8) (w := 12) (by decide) (by decide) (by decide) (by decide))
    (x := 1) (y := 5) (z := 9) (w := 13) (by decide) (by decide) (by decide) (by decide))
    (x := 2) (y := 6) (z := 10) (w := 14) (by decide) (by decide) (by decide) (by decide))
    (x := 3) (y := 7) (z := 11) (w := 15) (by decide) (by decide) (by decide) (by decide))
    (x := 0) (y := 5) (z := 10) (w := 15) (by decide) (by decide) (by decide) (by decide))
    (x := 1) (y := 6) (z := 11) (w := 12) (by decide) (by decide) (by decide) (by decide))
    (x := 2) (y := 7) (z := 8) (w := 13) (by decide) (by decide) (by decide) (by decide))
    (x := 3) (y := 4) (z := 9) (w := 14) (by decide) (by decide) (by decide) (by decide)

theorem rounds_succ (k : Nat) (s : State) : rounds (k + 1) s = rounds k (innerBlock s) := rfl

theorem rel_rounds (l : List Nat) : ∀ (a : Array UInt32) (s : State), Rel a s →
    Rel (l.foldl (fun s _ => innerI s) a) (rounds l.length s) := by
  induction l with
  | nil => intro a s h; exact h
  | cons _ l ih =>
    intro a s h
    rw [List.foldl_cons, List.length_cons, rounds_succ]
    exact ih _ _ (rel_inner h)

/-- The block function, with the double round named. -/
theorem block_def (key : ByteArray) (c : UInt32) (nonce : ByteArray) : ChaCha20.block key c nonce =
    let s0 := ChaCha20.initState key c nonce
    let s := (List.range 10).foldl (fun s _ => innerI s) s0
    ⟨Array.ofFn (n := 64) fun i =>
      ((s[i.val / 4]! + s0[i.val / 4]!) >>> (8 * (i.val % 4)).toUInt32).toUInt8⟩ := rfl

/-! ## Reading the key and nonce -/

theorem byteAt_oct (b : ByteArray) (i : Nat) : (byteAt b i).toNat = oct (toL b) i := by
  rw [SHA2Props.byteAt_octet]; rfl

theorem le32_nat (x0 x1 x2 x3 : Nat) (h0 : x0 < 256) (h1 : x1 < 256) (h2 : x2 < 256)
    (h3 : x3 < 256) :
    ((x0 ||| (x1 <<< 8) % 2 ^ 32) ||| (x2 <<< 16) % 2 ^ 32) ||| (x3 <<< 24) % 2 ^ 32 =
      x0 + 256 * x1 + 65536 * x2 + 16777216 * x3 := by
  have a1 : (x1 <<< 8) % 2 ^ 32 = x1 <<< 8 := Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  have a2 : (x2 <<< 16) % 2 ^ 32 = x2 <<< 16 := Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  have a3 : (x3 <<< 24) % 2 ^ 32 = x3 <<< 24 := Nat.mod_eq_of_lt (by rw [Nat.shiftLeft_eq]; omega)
  rw [a1, a2, a3, or_shl x0 x1 8 (by omega), or_shl (x0 + x1 * 2 ^ 8) x2 16 (by omega),
    or_shl (x0 + x1 * 2 ^ 8 + x2 * 2 ^ 16) x3 24 (by omega)]
  omega

theorem le32_toNat (b : ByteArray) (i : Nat) : (ChaCha20.le32 b i).toNat = le32 (toL b) i := by
  unfold ChaCha20.le32 le32
  simp only [UInt32.toNat_or, UInt32.toNat_shiftLeft, UInt8.toNat_toUInt32, ← byteAt_oct]
  exact le32_nat _ _ _ _ (byteAt b i).toNat_lt (byteAt b (i + 1)).toNat_lt
    (byteAt b (i + 2)).toNat_lt (byteAt b (i + 3)).toNat_lt

theorem rel_init (key : ByteArray) (c : UInt32) (nonce : ByteArray) :
    Rel (ChaCha20.initState key c nonce) (initial (toL key) c.toNat (toL nonce)) := by
  refine ⟨rfl, fun i hi => ?_⟩
  have hc : c.toNat % W = c.toNat := Nat.mod_eq_of_lt c.toNat_lt
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => exact le32_toNat key 0
  | 5, _ => exact le32_toNat key 4
  | 6, _ => exact le32_toNat key 8
  | 7, _ => exact le32_toNat key 12
  | 8, _ => exact le32_toNat key 16
  | 9, _ => exact le32_toNat key 20
  | 10, _ => exact le32_toNat key 24
  | 11, _ => exact le32_toNat key 28
  | 12, _ => exact hc.symm
  | 13, _ => exact le32_toNat nonce 0
  | 14, _ => exact le32_toNat nonce 4
  | 15, _ => exact le32_toNat nonce 8
  | n + 16, h => exact absurd h (by omega)

/-! ## §2.3 The block function -/

theorem toUInt8_mod (x : Nat) : (x % 256).toUInt8 = x.toUInt8 := by
  apply UInt8.toNat_inj.mp
  simp [Nat.toUInt8, UInt8.toNat_ofNat]

theorem pow256 (j : Nat) : (256 : Nat) ^ j = 2 ^ (8 * j) := by
  rw [Nat.pow_mul]

/-- **§2.3: `ChaCha20.block` is `chacha20_block`**, for every key, counter and nonce. -/
theorem block_eq (key : ByteArray) (c : UInt32) (nonce : ByteArray) :
    toL (ChaCha20.block key c nonce) = block (toL key) c.toNat (toL nonce) := by
  have h0 := rel_init key c nonce
  have hr := rel_rounds (List.range 10) _ _ h0
  rw [List.length_range] at hr
  rw [block_def]
  unfold block serialize
  simp only [List.length_range] at *
  generalize ChaCha20.initState key c nonce = a0 at *
  generalize initial (toL key) c.toNat (toL nonce) = s0 at *
  rw [toL_ofFn]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  have hi : i / 4 < 16 := by simp at h1; omega
  have hk : 8 * (i % 4) < 32 := by omega
  apply UInt8.toNat_inj.mp
  simp only [UInt32.toNat_toUInt8, UInt32.toNat_shiftRight, add_toNat, hr.2 _ hi, h0.2 _ hi]
  rw [show (8 * (i % 4)).toUInt32.toNat % 32 = 8 * (i % 4) by
      simp [Nat.toUInt32, UInt32.toNat_ofNat]; omega,
    Nat.shiftRight_eq_div_pow, ← pow256]
  simp [Nat.toUInt8, UInt8.toNat_ofNat]

/-! ## §2.4 Encryption -/

theorem keystream_toL (k : ByteArray) (c : UInt32) (n : ByteArray) (nb : Nat) :
    toL (ChaCha20.keystream k c n nb) =
      (List.range nb).flatMap fun j => toL (ChaCha20.block k (c + j.toUInt32) n) := by
  unfold ChaCha20.keystream
  induction nb with
  | zero => rfl
  | succ nb ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.flatMap_append,
      toL_append, ih]
    simp

theorem getD_flatMap_range {α} (f : Nat → List α) (hf : ∀ j, (f j).length = 64) (d : α) :
    ∀ n i, i < 64 * n → ((List.range n).flatMap f).getD i d = (f (i / 64)).getD (i % 64) d
  | 0, i, h => by omega
  | n + 1, i, h => by
    rw [List.range_succ, List.flatMap_append]
    have hl : ((List.range n).flatMap f).length = 64 * n := by
      clear h; induction n with
      | zero => rfl
      | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [hf]; omega
    by_cases hin : i < 64 * n
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [hl]; exact hin),
        ← List.getD_eq_getElem?_getD]
      exact getD_flatMap_range f hf d n i hin
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by rw [hl]; omega), hl,
        ← List.getD_eq_getElem?_getD]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show i / 64 = n by omega, show i % 64 = i - 64 * n by omega]

theorem block_counter (k : Octets) (c c' : Nat) (n : Octets) (h : c % W = c' % W) :
    block k c n = block k c' n := by
  unfold block
  have : initial k c n = initial k c' n := by funext i; simp only [initial, h]
  rw [this]

/-- **§2.4: `ChaCha20.encrypt` is `chacha20_encrypt`**, for every key, counter, nonce and
plaintext (the block counter is a 32-bit word in both). -/
theorem encrypt_eq (key : ByteArray) (c : UInt32) (nonce m : ByteArray) :
    toL (ChaCha20.encrypt key c nonce m) = encrypt (toL key) c.toNat (toL nonce) (toL m) := by
  unfold ChaCha20.encrypt encrypt
  rw [toL_xorWith]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_ofFn, List.getElem_map, List.getElem_range]
  simp only [List.length_ofFn] at h1
  have hks : byteAt (ChaCha20.keystream key c nonce ((m.size + 63) / 64)) i =
      (toL (ChaCha20.block key (c + (i / 64).toUInt32) nonce)).getD (i % 64) 0 := by
    rw [← getD_toL, keystream_toL, getD_flatMap_range _ (fun j => by simp) 0 _ i (by omega)]
  rw [hks, block_eq, getD_toL, block_counter (toL key) _ (c.toNat + i / 64) (toL nonce) (by
    simp only [W, UInt32.toNat_add, Nat.toUInt32, UInt32.toNat_ofNat']; omega)]

/-! ## §2.5 Poly1305 -/

theorem decodeLE_eq (b : ByteArray) : decodeLE b = leNum (toL b) := by
  unfold decodeLE leNum; rw [Array.foldr_toList]

theorem leNum_append (a b : Octets) : leNum (a ++ b) = leNum a + 256 ^ a.length * leNum b := by
  induction a with
  | nil => simp [leNum]
  | cons x a ih =>
    simp only [List.cons_append, leNum, List.foldr_cons, List.length_cons] at ih ⊢
    rw [ih, Nat.pow_succ]; grind

theorem toL_extract (b : ByteArray) (i j : Nat) : toL (b.extract i j) = ((toL b).drop i).take (j - i) := by
  simp only [toL, ByteArray.data_extract, Array.toList_extract, List.extract_eq_drop_take]

theorem leN_eq (n x : Nat) : toL (leN n x) = numToLE n x := by
  apply List.ext_getElem (by simp [leN, numToLE])
  intro i h1 h2
  simp [leN, numToLE, toUInt8_mod]

/-- **§2.5: `Poly1305.mac` is `poly1305_mac`**, for every key and message. The binaries run
`Poly1305.macFast` (`@[csimp]`), equal to `mac` by `Poly1305.macFast_eq`. -/
theorem mac_eq (key msg : ByteArray) : toL (Poly1305.mac key msg) = poly1305 (toL key) (toL msg) := by
  unfold Poly1305.mac poly1305
  simp only [leN_eq, decodeLE_eq, toL_extract, List.drop_zero, Nat.sub_zero,
    show (32 : Nat) - 16 = 16 from rfl, Poly1305.clampR, clamp, Poly1305.p, P, Array.length_toList,
    ByteArray.size]
  congr 2
  congr 1
  funext acc i
  have e1 : (msg.extract (16 * i) (16 * i + 16)).data.size = (((toL msg).drop (16 * i)).take 16).length := by
    rw [← Array.length_toList]
    show (toL _).length = _
    rw [toL_extract, Nat.add_sub_cancel_left]
  have e2 : leNum [1] = 1 := rfl
  rw [Nat.add_sub_cancel_left, e1, leNum_append, ← pow256, e2, Nat.mul_one, Nat.mul_comm]

theorem mac_fast_eq (key msg : ByteArray) :
    toL (Poly1305.macFast key msg) = poly1305 (toL key) (toL msg) := by
  rw [Poly1305.macFast_eq, mac_eq]

/-! ## §2.8 ChaCha20-Poly1305 -/

theorem pad16_eq (b : ByteArray) : toL (AEAD.pad16 b) = pad16 (toL b) := by
  unfold AEAD.pad16 pad16
  simp only [Array.length_toList]
  show toL (zeros _) = _
  have hs : b.data.size = b.size := rfl
  rw [hs]
  by_cases h : b.size % 16 = 0
  · rw [if_pos h, h]; rfl
  · have : (16 - b.size % 16) % 16 = 16 - b.size % 16 := Nat.mod_eq_of_lt (by omega)
    rw [if_neg h, this]; simp [zeros, toL]

theorem macData_eq (a c : ByteArray) : toL (AEAD.macData a c) = macData (toL a) (toL c) := by
  unfold AEAD.macData macData
  simp only [toL_append, pad16_eq, leN_eq]
  rfl

theorem chachaTag_eq (k n a c : ByteArray) :
    toL (AEAD.chachaTag k n a c) = poly1305 (polyKeyGen (toL k) (toL n)) (macData (toL a) (toL c)) := by
  unfold AEAD.chachaTag polyKeyGen
  rw [mac_eq, macData_eq, toL_extract, block_eq]
  simp

/-- **§2.8: sealing with a 32-byte key is `chacha20_aead_encrypt`**: the record layer's
`ciphertext ‖ tag` is the RFC's ciphertext followed by its tag. -/
theorem sealMsg_eq (k n a m : ByteArray) (hk : k.size = 32) :
    toL (AEAD.sealMsg k n a m) =
      (aeadEncrypt (toL a) (toL k) (toL n) (toL m)).1 ++ (aeadEncrypt (toL a) (toL k) (toL n) (toL m)).2 := by
  rw [AEAD.sealMsg_chacha k n a m (by omega), toL_append, chachaTag_eq, encrypt_eq]
  rfl

theorem toL_inj' (a b : ByteArray) (h : toL a = toL b) : a = b := by
  cases a; cases b; simp_all [toL]

/-- **§2.8: opening with a 32-byte key is ChaCha20-Poly1305 decryption**: the last 16 octets
are the tag; the plaintext is released exactly when the RFC's decryption accepts. -/
theorem openMsg_eq (k n a c : ByteArray) (hk : k.size = 32) :
    (AEAD.openMsg k n a c).map toL =
      if c.size < 16 then none else
        aeadDecrypt (toL a) (toL k) (toL n) ((toL c).take (c.size - 16)) ((toL c).drop (c.size - 16)) := by
  rw [AEAD.openMsg_chacha k n a c (by omega)]
  split
  · rfl
  · rename_i hs
    have hct : toL (c.extract 0 (c.size - 16)) = (toL c).take (c.size - 16) := by
      rw [toL_extract]; simp
    have htag : toL (c.extract (c.size - 16) c.size) = (toL c).drop (c.size - 16) := by
      rw [toL_extract, List.take_of_length_le]; simp
    unfold aeadDecrypt
    rw [← hct, ← htag, ← chachaTag_eq]
    by_cases ht : c.extract (c.size - 16) c.size = AEAD.chachaTag k n a (c.extract 0 (c.size - 16))
    · rw [if_pos ((ctEq_iff _ _).mpr ht), ht, if_pos rfl]
      simp [encrypt_eq]
    · rw [if_neg (fun e => ht ((ctEq_iff _ _).mp e)), if_neg (fun e => ht (toL_inj' _ _ e.symm))]
      rfl

end LeanTLS.Spec.ChaChaProps
