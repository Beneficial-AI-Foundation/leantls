import LeanTLS.Bytes
/-!
# AES-128 block cipher (FIPS 197)

Written from FIPS 197 (and its 2023 update, FIPS 197-upd1), with the standard's names:
* `xtime`, `gmul` — arithmetic in GF(2^8) modulo `m(x) = x^8 + x^4 + x^3 + x + 1` (§4.2);
* `ginv` — the multiplicative inverse, computed as `a^254` (`{00}` maps to itself);
  `ginv_mul` checks `a • ginv a = {01}` for all 255 non-zero bytes;
* `affine` — the affine transformation of §5.1.1, bit by bit;
* `sbox = affine ∘ ginv` (§5.1.1, SubBytes);
* `subBytes`, `shiftRows`, `mixColumns`, `addRoundKey` (§5.1.1–5.1.4) on the 16-byte state,
  byte `r + 4c` being `s[r,c]` (§3.4);
* `keyExpansion` (§5.2) and `cipher` (§5.1) for Nk = 4, Nr = 10.

**Speed.** The compiled code reads the S-box from the 256-entry table `sboxTable`:
`sbox_eq_sboxFast_at` proves (kernel `decide`, all 256 bytes) that the table is `sbox`, and the
`@[csimp]` lemma `sbox_eq_sboxFast` makes the compiler call `sboxFast` wherever `sbox` is used.
Every definition and theorem keeps talking about `sbox`.

**Not constant-time.** The table lookups are indexed by secret bytes (cache timing), and the
compiled code is whatever Lean's compiler produces.
-/
namespace LeanTLS.AES

/-! ## GF(2^8) (FIPS 197 §4.2) -/

/-- Multiplication by `x` (`{02}`) modulo `m(x)`: shift left, and reduce with `{1b}` when bit 7
    was set (§4.2.1). -/
def xtime (b : UInt8) : UInt8 := if b &&& 0x80 = 0 then b <<< 1 else (b <<< 1) ^^^ 0x1b

/-- The product `a • b` in GF(2^8): the sum (XOR) of `xtime^i(a)` over the bits `i` set in `b`
    (§4.2.1: "multiplication by any constant can be implemented by repeated use of xtime() and
    the addition of intermediate results"). -/
def gmul (a b : UInt8) : UInt8 :=
  ((List.range 8).foldl (fun (acc : UInt8 × UInt8) i =>
    (if (b >>> i.toUInt8) &&& 1 = 0 then acc.1 else acc.1 ^^^ acc.2, xtime acc.2)) (0, a)).1

/-- `a^n` for `n < 256`: square and multiply over the 8 bits of `n`, most significant first. -/
def gpow (a : UInt8) (n : Nat) : UInt8 :=
  (List.range 8).foldl (fun r i =>
    let r := gmul r r
    if n.testBit (7 - i) then gmul r a else r) 1

/-- The multiplicative inverse in GF(2^8), `a^254` (the group of non-zero elements has order
    255); `{00}` maps to `{00}` as §5.1.1 requires. -/
def ginv (a : UInt8) : UInt8 := gpow a 254

/-- `ginv` is the inverse: `a • ginv a = {01}` for every non-zero byte. -/
theorem ginv_mul : ∀ a : UInt8, a ≠ 0 → gmul a (ginv a) = 1 := by decide +kernel

theorem ginv_zero : ginv 0 = 0 := by decide +kernel

/-- `xtime` is multiplication by `{02}`, and `xtime b ⊕ b` multiplication by `{03}` (the two
    constants MixColumns uses, §5.1.3). -/
theorem xtime_eq_gmul : ∀ b : UInt8, xtime b = gmul b 2 ∧ (xtime b ^^^ b) = gmul b 3 := by
  decide +kernel

/-! ## SubBytes (§5.1.1) -/

/-- Bit `i` (mod 8) of `b`, as `0` or `1`. -/
def bit (b : UInt8) (i : Nat) : UInt8 := (b >>> (i % 8).toUInt8) &&& 1

/-- The affine transformation of §5.1.1 (equation 5.1):
    `b'_i = b_i ⊕ b_{(i+4) mod 8} ⊕ b_{(i+5) mod 8} ⊕ b_{(i+6) mod 8} ⊕ b_{(i+7) mod 8} ⊕ c_i`
    with `c = {63}`. -/
def affine (b : UInt8) : UInt8 :=
  (List.range 8).foldl (fun acc i =>
    acc ||| ((bit b i ^^^ bit b (i + 4) ^^^ bit b (i + 5) ^^^ bit b (i + 6) ^^^ bit b (i + 7) ^^^
      bit 0x63 i) <<< i.toUInt8)) 0

/-- The S-box: inverse in GF(2^8), then the affine transformation. -/
def sbox (b : UInt8) : UInt8 := affine (ginv b)

/-- The S-box as a table (FIPS 197 Figure 7), row by row. -/
def sboxTable : Array UInt8 := #[
  0x63, 0x7c, 0x77, 0x7b, 0xf2, 0x6b, 0x6f, 0xc5, 0x30, 0x01, 0x67, 0x2b, 0xfe, 0xd7, 0xab, 0x76,
  0xca, 0x82, 0xc9, 0x7d, 0xfa, 0x59, 0x47, 0xf0, 0xad, 0xd4, 0xa2, 0xaf, 0x9c, 0xa4, 0x72, 0xc0,
  0xb7, 0xfd, 0x93, 0x26, 0x36, 0x3f, 0xf7, 0xcc, 0x34, 0xa5, 0xe5, 0xf1, 0x71, 0xd8, 0x31, 0x15,
  0x04, 0xc7, 0x23, 0xc3, 0x18, 0x96, 0x05, 0x9a, 0x07, 0x12, 0x80, 0xe2, 0xeb, 0x27, 0xb2, 0x75,
  0x09, 0x83, 0x2c, 0x1a, 0x1b, 0x6e, 0x5a, 0xa0, 0x52, 0x3b, 0xd6, 0xb3, 0x29, 0xe3, 0x2f, 0x84,
  0x53, 0xd1, 0x00, 0xed, 0x20, 0xfc, 0xb1, 0x5b, 0x6a, 0xcb, 0xbe, 0x39, 0x4a, 0x4c, 0x58, 0xcf,
  0xd0, 0xef, 0xaa, 0xfb, 0x43, 0x4d, 0x33, 0x85, 0x45, 0xf9, 0x02, 0x7f, 0x50, 0x3c, 0x9f, 0xa8,
  0x51, 0xa3, 0x40, 0x8f, 0x92, 0x9d, 0x38, 0xf5, 0xbc, 0xb6, 0xda, 0x21, 0x10, 0xff, 0xf3, 0xd2,
  0xcd, 0x0c, 0x13, 0xec, 0x5f, 0x97, 0x44, 0x17, 0xc4, 0xa7, 0x7e, 0x3d, 0x64, 0x5d, 0x19, 0x73,
  0x60, 0x81, 0x4f, 0xdc, 0x22, 0x2a, 0x90, 0x88, 0x46, 0xee, 0xb8, 0x14, 0xde, 0x5e, 0x0b, 0xdb,
  0xe0, 0x32, 0x3a, 0x0a, 0x49, 0x06, 0x24, 0x5c, 0xc2, 0xd3, 0xac, 0x62, 0x91, 0x95, 0xe4, 0x79,
  0xe7, 0xc8, 0x37, 0x6d, 0x8d, 0xd5, 0x4e, 0xa9, 0x6c, 0x56, 0xf4, 0xea, 0x65, 0x7a, 0xae, 0x08,
  0xba, 0x78, 0x25, 0x2e, 0x1c, 0xa6, 0xb4, 0xc6, 0xe8, 0xdd, 0x74, 0x1f, 0x4b, 0xbd, 0x8b, 0x8a,
  0x70, 0x3e, 0xb5, 0x66, 0x48, 0x03, 0xf6, 0x0e, 0x61, 0x35, 0x57, 0xb9, 0x86, 0xc1, 0x1d, 0x9e,
  0xe1, 0xf8, 0x98, 0x11, 0x69, 0xd9, 0x8e, 0x94, 0x9b, 0x1e, 0x87, 0xe9, 0xce, 0x55, 0x28, 0xdf,
  0x8c, 0xa1, 0x89, 0x0d, 0xbf, 0xe6, 0x42, 0x68, 0x41, 0x99, 0x2d, 0x0f, 0xb0, 0x54, 0xbb, 0x16]

def sboxFast (b : UInt8) : UInt8 := sboxTable.getD b.toNat 0

/-- **The table is the S-box**, at every byte (checked by the kernel). -/
theorem sbox_eq_sboxFast_at : ∀ b : UInt8, sbox b = sboxFast b := by decide +kernel

/-- Compile `sbox` as the table lookup (justified by `sbox_eq_sboxFast_at`). -/
@[csimp] theorem sbox_eq_sboxFast : @sbox = @sboxFast := funext sbox_eq_sboxFast_at

/-! ## The round transformations (§5.1) on the 16-byte state; byte `r + 4c` is `s[r,c]` -/

def subBytes (s : ByteArray) : ByteArray := ⟨Array.ofFn (n := 16) fun i => sbox (byteAt s i)⟩

/-- `s'[r,c] = s[r, (c + r) mod 4]` (§5.1.2, equation 5.3). -/
def shiftRows (s : ByteArray) : ByteArray :=
  ⟨Array.ofFn (n := 16) fun i => byteAt s (i.val % 4 + 4 * ((i.val / 4 + i.val % 4) % 4))⟩

/-- `s'[r,c] = ({02} • s[r,c]) ⊕ ({03} • s[r+1,c]) ⊕ s[r+2,c] ⊕ s[r+3,c]`, rows mod 4
    (§5.1.3, equation 5.6), with `{02} • b = xtime b` and `{03} • b = xtime b ⊕ b`
    (`xtime_eq_gmul`). -/
def mixColumns (s : ByteArray) : ByteArray :=
  ⟨Array.ofFn (n := 16) fun i =>
    let r := i.val % 4
    let c := i.val / 4
    let a (k : Nat) : UInt8 := byteAt s ((r + k) % 4 + 4 * c)
    xtime (a 0) ^^^ (xtime (a 1) ^^^ a 1) ^^^ a 2 ^^^ a 3⟩

/-- XOR round key `round` (words `4·round … 4·round + 3` of the schedule) into the state
    (§5.1.4). -/
def addRoundKey (s w : ByteArray) (round : Nat) : ByteArray :=
  xorWith s (w.extract (16 * round) (16 * round + 16))

/-! ## Key expansion (§5.2), Nk = 4, Nr = 10 -/

/-- SubWord: the S-box on each byte of a 4-byte word. -/
def subWord (w : ByteArray) : ByteArray := ⟨Array.ofFn (n := 4) fun i => sbox (byteAt w i)⟩

/-- RotWord: `[a0, a1, a2, a3] ↦ [a1, a2, a3, a0]`. -/
def rotWord (w : ByteArray) : ByteArray := ⟨Array.ofFn (n := 4) fun i => byteAt w ((i.val + 1) % 4)⟩

/-- `x^j` in GF(2^8). -/
def xpow : Nat → UInt8
  | 0 => 1
  | j + 1 => xtime (xpow j)

/-- `Rcon[j] = [x^(j-1), {00}, {00}, {00}]`. -/
def rcon (j : Nat) : ByteArray := ⟨#[xpow (j - 1), 0, 0, 0]⟩

/-- The key schedule: words `w[0] … w[43]` as 176 bytes. `w[i] = key word i` for `i < 4`; then
    `temp = w[i-1]`, replaced by `SubWord(RotWord(temp)) ⊕ Rcon[i/4]` when `i mod 4 = 0`, and
    `w[i] = w[i-4] ⊕ temp`. (For a 16-byte key.) -/
def keyExpansion (key : ByteArray) : ByteArray :=
  (List.range 40).foldl (fun w j =>
    let i := j + 4
    let temp := w.extract (4 * (i - 1)) (4 * i)
    let temp := if i % 4 = 0 then xorWith (subWord (rotWord temp)) (rcon (i / 4)) else temp
    w ++ xorWith (w.extract (4 * (i - 4)) (4 * (i - 3))) temp) (key.extract 0 16)

/-! ## The cipher (§5.1) -/

/-- Cipher with an expanded key `w`: AddRoundKey(0); rounds 1–9: SubBytes, ShiftRows,
    MixColumns, AddRoundKey; round 10 without MixColumns. -/
def cipherW (w input : ByteArray) : ByteArray :=
  let s := addRoundKey input w 0
  let s := (List.range 9).foldl (fun s r =>
    addRoundKey (mixColumns (shiftRows (subBytes s))) w (r + 1)) s
  addRoundKey (shiftRows (subBytes s)) w 10

/-- AES-128 encryption of one 16-byte block under a 16-byte key: `CIPH_K` of SP 800-38D. -/
def encrypt (key block : ByteArray) : ByteArray := cipherW (keyExpansion key) block

@[simp] theorem shiftRows_size (s : ByteArray) : (shiftRows s).size = 16 := Array.size_ofFn

@[simp] theorem addRoundKey_size (s w : ByteArray) (r : Nat) : (addRoundKey s w r).size = s.size :=
  xorWith_size _ _

/-- The cipher always outputs one 16-byte block. -/
@[simp] theorem cipherW_size (w input : ByteArray) : (cipherW w input).size = 16 := by
  simp [cipherW]

@[simp] theorem encrypt_size (k b : ByteArray) : (encrypt k b).size = 16 := cipherW_size _ _

end LeanTLS.AES
