import LeanTLS.GCM
import LeanTLS.Der.Sec1
/-!
# AES-128-GCM for the kernel: the same functions over numbers

`decide +kernel` on the published AES and GCM vectors makes Lean's kernel compute `AES.encrypt` and
`GCM.encrypt` as they are written: an S-box from a 254th power in GF(2^8), byte arrays cut and
joined at every step. That took up to 8 GB of memory for one test case. The functions here compute
the same results from numbers, with the kernel's built-in arithmetic and the S-box as a table,
in under 1 GB. They are used in proofs only: nothing in CODE knows them.

Each is proved equal to the definition it stands for, for all inputs: `sbox_eq_sboxN`,
`keyExpansion_eq`, `cipherT_eq`, `keystream_eq`, `gfmul_eq`, `ghashT_eq` and `encrypt_eq`. A test
vector proved by rewriting with them is still a statement about `AES.encrypt` and `GCM.encrypt`.
-/
namespace LeanTLS.Spec.KernelEval
open LeanTLS

/-! ## Bytes of numbers -/

/-- Byte `k` of `n`, counted from the least significant end. -/
def byteN (n k : Nat) : Nat := n / 256 ^ k % 256

/-- The S-box of FIPS 197 §5.1.1 (Table 4) as one number: byte `b` is `sbox b`
    (`sbox_eq_sboxN`). -/
def sboxTable : Nat := 0x16bb54b00f2d99416842e6bf0d89a18cdf2855cee9871e9b948ed9691198f8e19e1dc186b95735610ef6034866b53e708a8bbd4b1f74dde8c6b4a61c2e2578ba08ae7a65eaf4566ca94ed58d6d37c8e779e4959162acd3c25c2406490a3a32e0db0b5ede14b8ee4688902a22dc4f816073195d643d7ea7c41744975fec130ccdd2f3ff1021dab6bcf5389d928f40a351a89f3c507f02f94585334d43fbaaefd0cf584c4a39becb6a5bb1fc20ed00d153842fe329b3d63b52a05a6e1b1a2c830975b227ebe28012079a059618c323c7041531d871f1e5a534ccf73f362693fdb7c072a49cafa2d4adf04759fa7dc982ca76abd7fe2b670130c56f6bf27b777c63

/-- `sbox` by table lookup. -/
def sboxN (x : Nat) : Nat := byteN sboxTable x

/-- `xtime` on a number below 256. -/
def xtimeN (x : Nat) : Nat := (2 * x % 256) ^^^ (x / 128 * 27)

/-- **The table is the S-box**, at all 256 bytes (kernel; through the circuit `sboxCT`, which
    `AES.sbox_eq_sboxCT_at` proves equal to `sbox`). -/
theorem sbox_eq_sboxN : ∀ b : UInt8, AES.sbox b = (sboxN b.toNat).toUInt8 := by
  simp only [AES.sbox_eq_sboxCT_at]; decide +kernel

theorem sboxN_lt (x : Nat) : sboxN x < 256 := Nat.mod_lt _ (by decide)

theorem xtime_eq_xtimeN : ∀ b : UInt8, AES.xtime b = (xtimeN b.toNat).toUInt8 := by decide +kernel

theorem byteAt_ofFn {n : Nat} (f : Fin n → UInt8) (i : Nat) (h : i < n) :
    byteAt ⟨Array.ofFn f⟩ i = f ⟨i, h⟩ := by
  rw [byteAt_eq _ _ (by simpa using h)]; simp

theorem byteAt_beN' (n x i : Nat) (h : i < n) : byteAt (beN n x) i = (byteN x (n - 1 - i)).toUInt8 := by
  rw [beN, byteAt_ofFn _ _ h]
  apply UInt8.toNat_inj.mp
  simp [byteN, Nat.toUInt8]

theorem byteAt_extract (b : ByteArray) (a c i : Nat) (h : a + i < c) (hc : c ≤ b.size) :
    byteAt (b.extract a c) i = byteAt b (a + i) := by
  have h1 : i < (b.extract a c).data.size := by
    simp only [ByteArray.data_extract, Array.size_extract]; have : b.data.size = b.size := rfl; omega
  have h2 : a + i < b.data.size := by have : b.data.size = b.size := rfl; omega
  rw [byteAt_eq _ _ h1, byteAt_eq _ _ h2]
  simp

theorem toUInt8_xor (a b : Nat) : (a ^^^ b).toUInt8 = a.toUInt8 ^^^ b.toUInt8 := by
  simp [Nat.toUInt8, UInt8.ofNat_xor]

theorem toNat_toUInt8 (a : Nat) (h : a < 256) : a.toUInt8.toNat = a := by
  simp [Nat.toUInt8]; omega

theorem byteN_lt (n k : Nat) : byteN n k < 256 := Nat.mod_lt _ (by decide)

/-! ## The cipher -/

/-- State byte `i` after SubBytes and ShiftRows. -/
def srN (n i : Nat) : Nat := sboxN (byteN n (15 - (i % 4 + 4 * ((i / 4 + i % 4) % 4))))

/-- … and after MixColumns. -/
def mcN (n i : Nat) : Nat :=
  let a (k : Nat) : Nat := srN n ((i % 4 + k) % 4 + 4 * (i / 4))
  xtimeN (a 0) ^^^ (xtimeN (a 1) ^^^ a 1) ^^^ a 2 ^^^ a 3

/-- Round `r + 1` (1–9) on the state `n`, with the key schedule `W` (176 bytes). -/
def roundN (W n r : Nat) : Nat :=
  decodeBE ⟨Array.ofFn (n := 16) fun i => (mcN n i ^^^ byteN W (175 - (16 * (r + 1) + i))).toUInt8⟩

/-- The cipher on the block `n` with the key schedule `W`. -/
def encN (W n : Nat) : Nat :=
  let n := decodeBE ⟨Array.ofFn (n := 16) fun i => (byteN n (15 - i) ^^^ byteN W (175 - i)).toUInt8⟩
  let n := (List.range 9).foldl (roundN W) n
  decodeBE ⟨Array.ofFn (n := 16) fun i => (srN n i ^^^ byteN W (175 - (160 + i))).toUInt8⟩

theorem beN16_decode (f : Fin 16 → UInt8) : beN 16 (decodeBE ⟨Array.ofFn f⟩) = ⟨Array.ofFn f⟩ := by
  have := Der.beN_decodeBE (⟨Array.ofFn f⟩ : ByteArray)
  rwa [show (⟨Array.ofFn f⟩ : ByteArray).size = 16 from Array.size_ofFn] at this

theorem rk (W R i : Nat) (hR : R ≤ 10) (h : i < 16) :
    byteAt ((beN 176 W).extract (16 * R) (16 * R + 16)) i = (byteN W (175 - (16 * R + i))).toUInt8 := by
  rw [byteAt_extract _ _ _ _ (by omega) (by rw [beN_size]; omega), byteAt_beN' _ _ _ (by omega)]

theorem srN_lt (n i : Nat) : srN n i < 256 := Nat.mod_lt _ (by decide)

theorem srN_eq (n i : Nat) (h : i < 16) :
    byteAt (AES.shiftRows (AES.subBytes (beN 16 n))) i = (srN n i).toUInt8 := by
  rw [AES.shiftRows, byteAt_ofFn _ _ h]
  simp only []
  rw [AES.subBytes, byteAt_ofFn _ _ (by omega), byteAt_beN' _ _ _ (by simp only []; omega), sbox_eq_sboxN,
    toNat_toUInt8 _ (byteN_lt _ _)]
  rfl

theorem mcN_eq (n i : Nat) (h : i < 16) :
    byteAt (AES.mixColumns (AES.shiftRows (AES.subBytes (beN 16 n)))) i = (mcN n i).toUInt8 := by
  rw [AES.mixColumns, byteAt_ofFn _ _ h]
  simp only [mcN]
  rw [srN_eq _ _ (by omega), srN_eq _ _ (by omega), srN_eq _ _ (by omega), srN_eq _ _ (by omega)]
  simp only [xtime_eq_xtimeN, toNat_toUInt8 _ (srN_lt _ _), toUInt8_xor]

theorem roundN_eq (W n r : Nat) (hr : r < 9) :
    AES.addRoundKey (AES.mixColumns (AES.shiftRows (AES.subBytes (beN 16 n)))) (beN 176 W) (r + 1) =
      beN 16 (roundN W n r) := by
  rw [roundN, beN16_decode, AES.addRoundKey]
  refine ext_byteAt _ _ ?_ fun i hi => ?_
  · rw [xorWith_size]; simp [AES.mixColumns, ByteArray.size]
  · have hi : i < 16 := by rw [xorWith_size] at hi; simpa [AES.mixColumns, ByteArray.size] using hi
    rw [byteAt_xorWith _ _ _ (by simpa [AES.mixColumns, ByteArray.size] using hi), mcN_eq _ _ hi,
      rk _ _ _ (by omega) hi, byteAt_ofFn _ _ hi, toUInt8_xor]

theorem fold_eq (W : Nat) : ∀ (l : List Nat), (∀ r ∈ l, r < 9) → ∀ n,
    l.foldl (fun s r => AES.addRoundKey (AES.mixColumns (AES.shiftRows (AES.subBytes s))) (beN 176 W) (r + 1))
      (beN 16 n) = beN 16 (l.foldl (roundN W) n)
  | [], _, _ => rfl
  | r :: l, h, n => by
    simp only [List.foldl_cons]
    rw [roundN_eq _ _ _ (h r (List.mem_cons_self ..))]
    exact fold_eq W l (fun r' h' => h r' (List.mem_cons_of_mem _ h')) _

/-- **The cipher over numbers is the cipher.** -/
theorem encN_eq (W n : Nat) : AES.cipherW (beN 176 W) (beN 16 n) = beN 16 (encN W n) := by
  rw [AES.cipherW_def]
  have h0 : AES.addRoundKey (beN 16 n) (beN 176 W) 0 =
      beN 16 (decodeBE ⟨Array.ofFn (n := 16) fun i => (byteN n (15 - i) ^^^ byteN W (175 - i)).toUInt8⟩) := by
    rw [beN16_decode, AES.addRoundKey]
    refine ext_byteAt _ _ (by rw [xorWith_size, beN_size]; exact Array.size_ofFn.symm) fun i hi => ?_
    have hi : i < 16 := by rwa [xorWith_size, beN_size] at hi
    rw [byteAt_xorWith _ _ _ (by rwa [beN_size]), byteAt_beN' _ _ _ hi, rk _ _ _ (by omega) hi,
      byteAt_ofFn _ _ hi, toUInt8_xor]
    simp
  simp only [h0, encN]
  rw [fold_eq W _ (fun r hr => List.mem_range.mp hr), beN16_decode, AES.addRoundKey]
  refine ext_byteAt _ _ (by rw [xorWith_size, AES.shiftRows_size]; exact Array.size_ofFn.symm) fun i hi => ?_
  have hi : i < 16 := by rwa [xorWith_size, AES.shiftRows_size] at hi
  rw [byteAt_xorWith _ _ _ (by rwa [AES.shiftRows_size]), srN_eq _ _ hi, rk _ _ _ (by omega) hi,
    byteAt_ofFn _ _ hi, toUInt8_xor]

/-- `cipherW` on a block of any size (the cipher over numbers when it has 16 bytes). -/
def cipherT (W : Nat) (b : ByteArray) : ByteArray :=
  if b.size = 16 then beN 16 (encN W (decodeBE b)) else AES.cipherW (beN 176 W) b

theorem cipherT_eq (W : Nat) (b : ByteArray) : AES.cipherW (beN 176 W) b = cipherT W b := by
  unfold cipherT
  split
  · rename_i h
    rw [← encN_eq, ← h, Der.beN_decodeBE]
  · rfl

/-! ## Key expansion -/

theorem extract_beN (n x a b : Nat) (h : a ≤ b) (hb : b ≤ n) :
    (beN n x).extract a b = beN (b - a) (x / 256 ^ (n - b)) := by
  refine ext_byteAt _ _ (by simp [ByteArray.size_extract, beN_size]; omega) fun i hi => ?_
  have hi : i < b - a := by simp [ByteArray.size_extract, beN_size] at hi; omega
  rw [byteAt_extract _ _ _ _ (by omega) (by rwa [beN_size]), byteAt_beN' _ _ _ (by omega),
    byteAt_beN' _ _ _ hi, byteN, byteN, Nat.div_div_eq_div_mul, ← Nat.pow_add]
  congr 5; omega

theorem byteAt_append (a b : ByteArray) (i : Nat) :
    byteAt (a ++ b) i = if i < a.size then byteAt a i else byteAt b (i - a.size) := by
  simp only [byteAt_eq_getD, ByteArray.data_append, Array.getD_eq_getD_getElem?, Array.getElem?_append]
  rw [show a.data.size = a.size from rfl]
  split <;> rfl

theorem append_beN (a b x y : Nat) : beN a x ++ beN b y = beN (a + b) (x * 256 ^ b + y % 256 ^ b) := by
  have hy : y % 256 ^ b < 256 ^ b := Nat.mod_lt _ (Nat.pow_pos (by decide))
  refine ext_byteAt _ _ (by simp [ByteArray.size_append, beN_size]) fun i hi => ?_
  have hi : i < a + b := by simpa [ByteArray.size_append, beN_size] using hi
  rw [byteAt_append, beN_size, byteAt_beN' _ _ _ hi]
  split
  · rename_i h
    rw [byteAt_beN' _ _ _ h, byteN, byteN, show a + b - 1 - i = b + (a - 1 - i) by omega, Nat.pow_add,
      ← Nat.div_div_eq_div_mul, Nat.mul_comm x, Nat.mul_add_div (Nat.pow_pos (by decide)),
      Nat.div_eq_of_lt hy, Nat.add_zero]
  · rename_i h
    rw [byteAt_beN' _ _ _ (by omega), byteN, byteN, show a + b - 1 - i = b - 1 - (i - a) by omega]
    generalize hk : b - 1 - (i - a) = k
    have e : (256 : Nat) ^ b = 256 ^ k * (256 * 256 ^ (b - k - 1)) := by
      rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
    congr 1
    rw [e, show x * (256 ^ k * (256 * 256 ^ (b - k - 1))) =
      256 ^ k * (256 * (x * 256 ^ (b - k - 1))) by ac_rfl, Nat.mul_add_div (Nat.pow_pos (by decide)),
      Nat.mod_mul_right_div_self, Nat.mul_add_mod, Nat.mod_mod_of_dvd _ ⟨_, rfl⟩]

/-- Byte `i` of `temp` in step `j` of the key expansion, from the bytes so far, `N`. -/
def tempN (N j i : Nat) : Nat :=
  if (j + 4) % 4 = 0 then
    sboxN (byteN N (3 - (i + 1) % 4)) ^^^ (if i = 0 then (AES.xpow ((j + 4) / 4 - 1)).toNat else 0)
  else byteN N (3 - i)

/-- `keyStep` on the words so far, `N`. -/
def keyStepN (N j : Nat) : Nat :=
  N * 256 ^ 4 + decodeBE ⟨Array.ofFn (n := 4) fun i => (byteN N (15 - i) ^^^ tempN N j i).toUInt8⟩ % 256 ^ 4

theorem keyStepN_eq (N j : Nat) :
    AES.keyStep (beN (16 + 4 * j) N) j = beN (16 + 4 * (j + 1)) (keyStepN N j) := by
  have e1 : (beN (16 + 4 * j) N).extract (4 * (j + 4 - 1)) (4 * (j + 4)) = beN 4 N := by
    rw [extract_beN _ _ _ _ (by omega) (by omega), show 4 * (j + 4) - 4 * (j + 4 - 1) = 4 by omega,
      show 16 + 4 * j - 4 * (j + 4) = 0 by omega]; simp
  have e2 : (beN (16 + 4 * j) N).extract (4 * (j + 4 - 4)) (4 * (j + 4 - 3)) = beN 4 (N / 256 ^ 12) := by
    rw [extract_beN _ _ _ _ (by omega) (by omega), show 4 * (j + 4 - 3) - 4 * (j + 4 - 4) = 4 by omega,
      show 16 + 4 * j - 4 * (j + 4 - 3) = 12 by omega]
  have h4 : ∀ f : Fin 4 → UInt8, beN 4 (decodeBE ⟨Array.ofFn f⟩) = ⟨Array.ofFn f⟩ := fun f => by
    have := Der.beN_decodeBE (⟨Array.ofFn f⟩ : ByteArray)
    rwa [show (⟨Array.ofFn f⟩ : ByteArray).size = 4 from Array.size_ofFn] at this
  unfold AES.keyStep keyStepN
  simp only [e1, e2]
  rw [show 16 + 4 * (j + 1) = (16 + 4 * j) + 4 by omega, ← append_beN, h4]
  congr 1
  refine ext_byteAt _ _ (by rw [xorWith_size, beN_size]; exact Array.size_ofFn.symm) fun i hi => ?_
  have hi : i < 4 := by rwa [xorWith_size, beN_size] at hi
  rw [byteAt_xorWith _ _ _ (by rwa [beN_size]), byteAt_ofFn _ _ hi, byteAt_beN' _ _ _ hi, toUInt8_xor]
  congr 1
  · rw [byteN, byteN, Nat.div_div_eq_div_mul, ← Nat.pow_add, show 12 + (4 - 1 - i) = 15 - i by omega]
  · unfold tempN
    split
    · rw [byteAt_xorWith _ _ _ (by simpa [AES.subWord, ByteArray.size] using hi), AES.subWord,
        byteAt_ofFn _ _ hi, AES.rotWord, byteAt_ofFn _ _ hi]
      simp only []
      rw [byteAt_beN' _ _ _ (Nat.mod_lt _ (by decide)), sbox_eq_sboxN, toNat_toUInt8 _ (byteN_lt _ _), toUInt8_xor]
      congr 1
      rw [AES.rcon, byteAt_eq_getD]
      match i, hi with
      | 0, _ => simp [Nat.toUInt8]
      | 1, _ => rfl
      | 2, _ => rfl
      | 3, _ => rfl
    · rw [byteAt_beN' _ _ _ hi]

/-- `keyExpansion` on the key `n`. -/
def keyN (n : Nat) : Nat := (List.range 40).foldl keyStepN n

theorem keyN_fold (n : Nat) : ∀ m : Nat, (List.range m).foldl AES.keyStep (beN 16 n) =
    beN (16 + 4 * m) ((List.range m).foldl keyStepN n)
  | 0 => rfl
  | m + 1 => by
    rw [List.range_succ, List.foldl_append, List.foldl_append, keyN_fold n m]
    exact keyStepN_eq _ _

/-- **Key expansion over numbers.** -/
theorem keyExpansion_eq (key : ByteArray) (h : key.size = 16) :
    AES.keyExpansion key = beN 176 (keyN (decodeBE key)) := by
  have e : key.extract 0 16 = beN 16 (decodeBE key) := by
    rw [← h, ByteArray.extract_zero_size, Der.beN_decodeBE]
  unfold AES.keyExpansion AES.keyExpansionM keyN
  rw [Leak.loopE_id, e, keyN_fold]

/-! ## GCM -/

/-- `GCM.keystream` from the key schedule `W`. -/
def keystreamN (W : Nat) (icb : ByteArray) (n : Nat) : ByteArray :=
  ((List.range n).foldl (fun (st : ByteArray × ByteArray) _ =>
    match st with
    | (acc, cb) => (acc ++ cipherT W cb, GCM.inc32 cb)) (ByteArray.empty, icb)).1

theorem keystream_eq (key icb : ByteArray) (n : Nat) (h : key.size = 16) :
    GCM.keystream key icb n = keystreamN (keyN (decodeBE key)) icb n := by
  unfold GCM.keystream GCM.keystreamM keystreamN
  simp only [Leak.loop_eq_pure, keyExpansion_eq key h, cipherT_eq]
  rfl

/-- `GCM.gctr` from the key schedule `W`. -/
def gctrN (W : Nat) (icb x : ByteArray) : ByteArray := xorWith x (keystreamN W icb ((x.size + 15) / 16))

theorem gctr_eq (key icb x : ByteArray) (h : key.size = 16) :
    GCM.gctr key icb x = gctrN (keyN (decodeBE key)) icb x := by rw [GCM.gctr, keystream_eq _ _ _ h]; rfl

theorem hashKey_eq (key : ByteArray) (h : key.size = 16) :
    GCM.hashKey key = encN (keyN (decodeBE key)) 0 % 256 ^ 16 := by
  have h0 : zeros 16 = beN 16 0 := by decide +kernel
  rw [GCM.hashKey, AES.encrypt, keyExpansion_eq key h, h0, encN_eq, Der.decodeBE_beN]

/-- The same bytes, rebuilt from one number: the kernel then works with that number instead of the
    computation `b`. -/
def lit (b : ByteArray) : ByteArray := beN b.size (decodeBE b)

theorem lit_eq (b : ByteArray) : lit b = b := Der.beN_decodeBE b

/-- `GCM.mulStep` without the two case distinctions. -/
def mulStepN (x : Nat) (zv : Nat × Nat) (i : Nat) : Nat × Nat :=
  (zv.1 ^^^ (x / 2 ^ (127 - i) % 2 * zv.2), zv.2 / 2 ^^^ (zv.2 % 2 * GCM.R))

theorem mulStep_eq (x : Nat) : GCM.mulStep x = mulStepN x := by
  funext zv i
  unfold GCM.mulStep mulStepN
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ (127 - i)) with h | h <;>
    rcases Nat.mod_two_eq_zero_or_one zv.2 with h' | h' <;> simp [h, h']

/-- `GCM.gfmul` (Algorithm 1) with the kernel's arithmetic. -/
def gfmulN (x y : Nat) : Nat := ((List.range 128).foldl (mulStepN x) (0, y % 2 ^ 128)).1

theorem gfmul_eq (x y : Nat) : GCM.gfmul x y = gfmulN x y := by rw [GCM.gfmul, mulStep_eq, gfmulN]

theorem foldl_congr' {α β : Type} (f g : β → α → β) : ∀ (l : List α) (b : β), (∀ b, ∀ a ∈ l, f b a = g b a) →
    l.foldl f b = l.foldl g b
  | [], _, _ => rfl
  | a :: l, b, h => by
    rw [List.foldl_cons, List.foldl_cons, h b a (List.mem_cons_self ..)]
    exact foldl_congr' f g l _ fun b a ha => h b a (List.mem_cons_of_mem _ ha)

/-- `GCM.ghash`, its blocks cut from one number. -/
def ghashN (h : Nat) (x : ByteArray) : Nat :=
  let n := decodeBE x
  let m := x.size / 16
  (List.range m).foldl (fun y i => gfmulN (y ^^^ (n / 256 ^ (16 * (m - 1 - i)) % 256 ^ 16)) h) 0

theorem ghash_eq (h : Nat) (x : ByteArray) (hx : x.size % 16 = 0) : GCM.ghash h x = ghashN h x := by
  rw [GCM.ghash_def, ghashN]
  refine foldl_congr' _ _ _ _ fun y i hi => ?_
  have hi := List.mem_range.mp hi
  have e : GCM.block x i = decodeBE x / 256 ^ (16 * (x.size / 16 - 1 - i)) % 256 ^ 16 := by
    rw [GCM.block]
    conv => lhs; rw [← lit_eq x]
    rw [lit, extract_beN _ _ _ _ (by omega) (by omega), Der.decodeBE_beN,
      show 16 * i + 16 - 16 * i = 16 by omega,
      show x.size - (16 * i + 16) = 16 * (x.size / 16 - 1 - i) by omega]
  rw [e, gfmul_eq]

/-- `GCM.ghash` on input of any size. -/
def ghashT (h : Nat) (x : ByteArray) : Nat := if x.size % 16 = 0 then ghashN h x else GCM.ghash h x

theorem ghashT_eq (h : Nat) (x : ByteArray) : GCM.ghash h x = ghashT h x := by
  unfold ghashT; split
  · exact ghash_eq _ _ ‹_›
  · rfl

/-- GCM-AE from the key schedule `W` and the hash key `H`. -/
def gcmN (W H : Nat) (iv aad p : ByteArray) : ByteArray × ByteArray :=
  let j := lit (if iv.size = 12 then iv ++ beN 4 1
    else beN 16 (ghashT H (iv ++ GCM.pad iv.size ++ zeros 8 ++ beN 8 (8 * iv.size))))
  let c := lit (gctrN W (GCM.inc32 j) p)
  (c, gctrN W j (beN 16 (ghashT H (aad ++ GCM.pad aad.size ++ c ++ GCM.pad c.size ++ beN 8 (8 * aad.size) ++
    beN 8 (8 * c.size)))))

/-- **GCM-AE over numbers is GCM-AE**, for every 16-byte key. -/
theorem encrypt_eq (key iv aad p : ByteArray) (h : key.size = 16) :
    GCM.encrypt key iv aad p = gcmN (keyN (decodeBE key)) (encN (keyN (decodeBE key)) 0 % 256 ^ 16) iv aad p := by
  simp only [GCM.encrypt, GCM.tag, gctr_eq _ _ _ h, hashKey_eq _ h, gcmN, lit_eq, GCM.j0, ghashT_eq]

end LeanTLS.Spec.KernelEval
