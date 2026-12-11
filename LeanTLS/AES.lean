import LeanTLS.Bytes
import LeanTLS.Leak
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

**What runs.** The compiled code computes the S-box with a Boolean circuit, `sboxCT` (no
table, no branch), and `xtime` as `xtimeCT` (no branch): `sbox_eq_sboxCT_at` and
`xtime_eq_xtimeCT_at` prove (kernel `decide`, all 256 bytes) that they are `sbox` and `xtime`,
and the `@[csimp]` lemmas make the compiler call them wherever `sbox`/`xtime` are used. Every
definition and theorem keeps talking about `sbox` and `xtime`. A table-based S-box would read
memory at secret indices (cache timing); this one does not.

**Constant trace.** `cipherM` reports one event per round transformation (`cipher_trace`, in
the model of `LeanTLS.Leak`): the same for every key and block. Every index into the state and
the key schedule is a constant. Outside the model: the compiled code is whatever Lean's
compiler (and the C compiler) produce; the byte operations are assumed to take the same time
for all values. Slow: AES-128-GCM records run at about 1.5 MB/s (README).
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

/-- The S-box as a Boolean circuit (Boyar–Peralta, "A new combinational logic minimization
    technique with applications to cryptology", 2009, gate list as in BearSSL's `aes_ct.c`):
    XOR, AND and XNOR gates on the bits of `b`, each bit held in the low bit of a byte. No
    table and no branch. Equal to `sbox` at every byte (`sbox_eq_sboxCT_at`, kernel). -/
def sboxCT (b : UInt8) : UInt8 :=
  let x0 := (b >>> 7) &&& 1
  let x1 := (b >>> 6) &&& 1
  let x2 := (b >>> 5) &&& 1
  let x3 := (b >>> 4) &&& 1
  let x4 := (b >>> 3) &&& 1
  let x5 := (b >>> 2) &&& 1
  let x6 := (b >>> 1) &&& 1
  let x7 := (b >>> 0) &&& 1
  let y14 := x3 ^^^ x5
  let y13 := x0 ^^^ x6
  let y9 := x0 ^^^ x3
  let y8 := x0 ^^^ x5
  let t0 := x1 ^^^ x2
  let y1 := t0 ^^^ x7
  let y4 := y1 ^^^ x3
  let y12 := y13 ^^^ y14
  let y2 := y1 ^^^ x0
  let y5 := y1 ^^^ x6
  let y3 := y5 ^^^ y8
  let t1 := x4 ^^^ y12
  let y15 := t1 ^^^ x5
  let y20 := t1 ^^^ x1
  let y6 := y15 ^^^ x7
  let y10 := y15 ^^^ t0
  let y11 := y20 ^^^ y9
  let y7 := x7 ^^^ y11
  let y17 := y10 ^^^ y11
  let y19 := y10 ^^^ y8
  let y16 := t0 ^^^ y11
  let y21 := y13 ^^^ y16
  let y18 := x0 ^^^ y16
  let t2 := y12 &&& y15
  let t3 := y3 &&& y6
  let t4 := t3 ^^^ t2
  let t5 := y4 &&& x7
  let t6 := t5 ^^^ t2
  let t7 := y13 &&& y16
  let t8 := y5 &&& y1
  let t9 := t8 ^^^ t7
  let t10 := y2 &&& y7
  let t11 := t10 ^^^ t7
  let t12 := y9 &&& y11
  let t13 := y14 &&& y17
  let t14 := t13 ^^^ t12
  let t15 := y8 &&& y10
  let t16 := t15 ^^^ t12
  let t17 := t4 ^^^ t14
  let t18 := t6 ^^^ t16
  let t19 := t9 ^^^ t14
  let t20 := t11 ^^^ t16
  let t21 := t17 ^^^ y20
  let t22 := t18 ^^^ y19
  let t23 := t19 ^^^ y21
  let t24 := t20 ^^^ y18
  let t25 := t21 ^^^ t22
  let t26 := t21 &&& t23
  let t27 := t24 ^^^ t26
  let t28 := t25 &&& t27
  let t29 := t28 ^^^ t22
  let t30 := t23 ^^^ t24
  let t31 := t22 ^^^ t26
  let t32 := t31 &&& t30
  let t33 := t32 ^^^ t24
  let t34 := t23 ^^^ t33
  let t35 := t27 ^^^ t33
  let t36 := t24 &&& t35
  let t37 := t36 ^^^ t34
  let t38 := t27 ^^^ t36
  let t39 := t29 &&& t38
  let t40 := t25 ^^^ t39
  let t41 := t40 ^^^ t37
  let t42 := t29 ^^^ t33
  let t43 := t29 ^^^ t40
  let t44 := t33 ^^^ t37
  let t45 := t42 ^^^ t41
  let z0 := t44 &&& y15
  let z1 := t37 &&& y6
  let z2 := t33 &&& x7
  let z3 := t43 &&& y16
  let z4 := t40 &&& y1
  let z5 := t29 &&& y7
  let z6 := t42 &&& y11
  let z7 := t45 &&& y17
  let z8 := t41 &&& y10
  let z9 := t44 &&& y12
  let z10 := t37 &&& y3
  let z11 := t33 &&& y4
  let z12 := t43 &&& y13
  let z13 := t40 &&& y5
  let z14 := t29 &&& y2
  let z15 := t42 &&& y9
  let z16 := t45 &&& y14
  let z17 := t41 &&& y8
  let t46 := z15 ^^^ z16
  let t47 := z10 ^^^ z11
  let t48 := z5 ^^^ z13
  let t49 := z9 ^^^ z10
  let t50 := z2 ^^^ z12
  let t51 := z2 ^^^ z5
  let t52 := z7 ^^^ z8
  let t53 := z0 ^^^ z3
  let t54 := z6 ^^^ z7
  let t55 := z16 ^^^ z17
  let t56 := z12 ^^^ t48
  let t57 := t50 ^^^ t53
  let t58 := z4 ^^^ t46
  let t59 := z3 ^^^ t54
  let t60 := t46 ^^^ t57
  let t61 := z14 ^^^ t57
  let t62 := t52 ^^^ t58
  let t63 := t49 ^^^ t58
  let t64 := z4 ^^^ t59
  let t65 := t61 ^^^ t62
  let t66 := z1 ^^^ t63
  let s0 := t59 ^^^ t63
  let s6 := t56 ^^^ t62 ^^^ 1
  let s7 := t48 ^^^ t60 ^^^ 1
  let t67 := t64 ^^^ t65
  let s3 := t53 ^^^ t66
  let s4 := t51 ^^^ t66
  let s5 := t47 ^^^ t65
  let s1 := t64 ^^^ s3 ^^^ 1
  let s2 := t55 ^^^ t67 ^^^ 1
  (s0 <<< 7) ||| (s1 <<< 6) ||| (s2 <<< 5) ||| (s3 <<< 4) ||| (s4 <<< 3) ||| (s5 <<< 2) |||
    (s6 <<< 1) ||| s7

/-- **The circuit is the S-box**, at every byte (checked by the kernel against `sbox`, which is
    computed from `ginv` and `affine`). -/
theorem sbox_eq_sboxCT_at : ∀ b : UInt8, sbox b = sboxCT b := by decide +kernel

/-- Compile `sbox` as the circuit (justified by `sbox_eq_sboxCT_at`). -/
@[csimp] theorem sbox_eq_sboxCT : @sbox = @sboxCT := funext sbox_eq_sboxCT_at

/-- `xtime` without a branch: the reduction constant is multiplied by bit 7. -/
def xtimeCT (b : UInt8) : UInt8 := (b <<< 1) ^^^ ((b >>> 7) * 0x1b)

theorem xtime_eq_xtimeCT_at : ∀ b : UInt8, xtime b = xtimeCT b := by decide +kernel

/-- Compile `xtime` (MixColumns) without the branch on bit 7. -/
@[csimp] theorem xtime_eq_xtimeCT : @xtime = @xtimeCT := funext xtime_eq_xtimeCT_at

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

/-- One word of the key schedule: word `i = j + 4` from the words before it: `temp = w[i-1]`,
    replaced by `SubWord(RotWord(temp)) ⊕ Rcon[i/4]` when `i mod 4 = 0`, and
    `w[i] = w[i-4] ⊕ temp`. -/
def keyStep (w : ByteArray) (j : Nat) : ByteArray :=
  let i := j + 4
  let temp := w.extract (4 * (i - 1)) (4 * i)
  let temp := if i % 4 = 0 then xorWith (subWord (rotWord temp)) (rcon (i / 4)) else temp
  w ++ xorWith (w.extract (4 * (i - 4)) (4 * (i - 3))) temp

/-- The operations of `keyStep` for word `j + 4`: they depend on the word's position only. -/
def keyStepEvs (j : Nat) : List Leak.Ev :=
  if (j + 4) % 4 = 0 then [.op "rotWord", .op "subWord", .op "rcon", .op "xorWord"]
  else [.op "xorWord"]

/-- Key expansion over a `Tick` monad (`LeanTLS.Leak`). -/
def keyExpansionM {m : Type → Type} [Monad m] [Leak.Tick m] (key : ByteArray) : m ByteArray :=
  Leak.loopE keyStepEvs (List.range 40) keyStep (key.extract 0 16)

/-- The key schedule: words `w[0] … w[43]` as 176 bytes. `w[i] = key word i` for `i < 4`, then
    `keyStep` (for a 16-byte key). `keyExpansionM` in `Id`. -/
def keyExpansion (key : ByteArray) : ByteArray := Id.run (keyExpansionM key)

/-! ## The cipher (§5.1) -/

/-- Cipher with an expanded key `w`: AddRoundKey(0); rounds 1–9: SubBytes, ShiftRows,
    MixColumns, AddRoundKey; round 10 without MixColumns. -/
def cipherM {m : Type → Type} [Monad m] [Leak.Tick m] (w input : ByteArray) : m ByteArray := do
  Leak.Tick.tick (.op "addRoundKey")
  let s := addRoundKey input w 0
  let s ← Leak.loop [.op "subBytes", .op "shiftRows", .op "mixColumns", .op "addRoundKey"]
    (List.range 9) (fun s r => addRoundKey (mixColumns (shiftRows (subBytes s))) w (r + 1)) s
  Leak.emitAll [.op "subBytes", .op "shiftRows", .op "addRoundKey"]
  pure (addRoundKey (shiftRows (subBytes s)) w 10)

/-- The cipher the binaries run: `cipherM` in `Id`. -/
def cipherW (w input : ByteArray) : ByteArray := Id.run (cipherM w input)

theorem cipherW_def (w input : ByteArray) : cipherW w input =
    let s := addRoundKey input w 0
    let s := (List.range 9).foldl (fun s r =>
      addRoundKey (mixColumns (shiftRows (subBytes s))) w (r + 1)) s
    addRoundKey (shiftRows (subBytes s)) w 10 := by
  (simp only [cipherW, cipherM, Leak.loop_eq_pure, Leak.emitAll_id, pure_bind, Id.run_pure]) <;> rfl

/-- AES-128 encryption of one 16-byte block under a 16-byte key: `CIPH_K` of SP 800-38D. -/
def encrypt (key block : ByteArray) : ByteArray := cipherW (keyExpansion key) block

@[simp] theorem shiftRows_size (s : ByteArray) : (shiftRows s).size = 16 := Array.size_ofFn

@[simp] theorem addRoundKey_size (s w : ByteArray) (r : Nat) : (addRoundKey s w r).size = s.size :=
  xorWith_size _ _

/-- The cipher always outputs one 16-byte block. -/
@[simp] theorem cipherW_size (w input : ByteArray) : (cipherW w input).size = 16 := by
  simp [cipherW_def]

@[simp] theorem encrypt_size (k b : ByteArray) : (encrypt k b).size = 16 := cipherW_size _ _

/-- **Constant trace** (model of `LeanTLS.Leak`): AddRoundKey, then 9 × (SubBytes, ShiftRows,
    MixColumns, AddRoundKey), then SubBytes, ShiftRows, AddRoundKey — for every key schedule
    and block. SubBytes is 16 evaluations of the circuit `sboxCT` (no table, no branch). -/
theorem cipher_trace (w input : ByteArray) :
    Leak.trace (cipherM (m := Leak.Rec) w input) =
      [.op "addRoundKey"] ++
      (List.replicate 9 [.op "subBytes", .op "shiftRows", .op "mixColumns", .op "addRoundKey"]).flatten ++
      [.op "subBytes", .op "shiftRows", .op "addRoundKey"] := by
  simp [cipherM, Leak.trace]

/-- **Constant trace** for the key schedule: the events depend on word positions only. -/
theorem keyExpansion_trace (key key' : ByteArray) :
    Leak.trace (keyExpansionM (m := Leak.Rec) key) = Leak.trace (keyExpansionM (m := Leak.Rec) key') := by
  simp [keyExpansionM, Leak.trace]

end LeanTLS.AES
