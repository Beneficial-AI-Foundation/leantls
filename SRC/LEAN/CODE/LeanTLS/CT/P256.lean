import LeanTLS.CT.CurveProps
import LeanTLS.CT.Ladder
/-!
# P-256 ECDH and public keys on fixed-width digits (what the binaries run)

* `EC.p256PublicCT rnd`, `EC.p256SharedCT rnd peer`: the client's (and server's) secp256r1 key
  share and shared secret, computed from the 32 private random bytes without any `Nat`
  operation on them: the bytes become digits with `Machine.pack`, the scalar
  `decodeBE rnd mod (n − 1) + 1` is a masked subtraction and an addition, `d·G` / `d·Q` is
  `smulP` (256 iterations, masks for every exceptional case), `Z⁻¹` a public-exponent power,
  and the coordinates leave as bytes through `Machine.byte`. The peer's point is public and is
  decoded and validated with `Nat` (`EC.Curve.decodePoint`).
  Proved equal to `(EC.p256Keygen rnd).2` and `EC.p256Shared (EC.p256Keygen rnd).1 peer` for
  every input (`p256PublicCT_eq`, `p256SharedCT_eq`).
* `EC.p256MulCT d`: `d·G` for a long-term key held as a `Nat` (`Sign.PrivKey.ec`), equal to
  `EC.P256.toAffine (EC.P256.smulFixed d EC.P256.G)`. The conversion of `d` to digits
  (`digitsOf`) is `Nat` division: its time depends on `d` only, the same at every use.

The only data-dependent branch left is on the final "result is ∞" mask, which is `none` in the
`Nat` code too (and cannot happen for `1 ≤ d < n` on a curve of prime order).
-/
namespace LeanTLS.CT
open Leak

/-- The P-256 base field. -/
def FP256 : Field := Field.ofModulus EC.P256.p

theorem FP256_ok : FP256.Ok := Field.okB_ok _ (by decide +kernel)
theorem FP256_p : EC.P256.p = FP256.p := rfl
theorem FP256_n : FP256.n = 8 := by decide +kernel

/-! ## Bytes and digits -/

theorem leVal_append : ∀ (u v : List UInt32), leVal (u ++ v) = leVal u + 256 ^ u.length * leVal v
  | [], v => by simp [leVal]
  | x :: xs, v => by
    simp only [List.cons_append, leVal, leVal_append xs v, List.length_cons, Nat.pow_succ]
    grind

theorem foldl_be (l : List UInt8) : ∀ acc : Nat,
    l.foldl (fun acc x => acc * 256 + x.toNat) acc =
      acc * 256 ^ l.length + leVal (l.map UInt8.toUInt32).reverse := by
  induction l with
  | nil => intro acc; simp [leVal]
  | cons a l ih =>
    intro acc
    simp only [List.foldl_cons, ih, List.map_cons, List.reverse_cons, leVal_append,
      List.length_reverse, List.length_map, List.length_cons, Nat.pow_succ]
    simp only [leVal, UInt8.toNat_toUInt32, Nat.mul_zero, Nat.add_zero]
    grind

theorem bytesW_eq (b : ByteArray) (n : Nat) (h : b.size = n) :
    bytesW b n = b.data.toList.map UInt8.toUInt32 := by
  apply List.ext_getElem
  · simp only [bytesW, List.length_map, List.length_range, Array.length_toList]
    exact h.symm
  · intro i h1 h2
    simp only [bytesW, List.getElem_map, List.getElem_range, byteAt_eq_getD,
      Array.getD_eq_getD_getElem?, Array.getElem_toList]
    have : i < b.data.size := by simpa [bytesW] using h2
    simp [Array.getElem?_eq_getElem this]

theorem decodeBE_leVal (b : ByteArray) (n : Nat) (h : b.size = n) :
    decodeBE b = leVal (bytesW b n).reverse := by
  rw [bytesW_eq b n h, decodeBE, ← Array.foldl_toList, foldl_be]
  simp

theorem bytesW_bytes (b : ByteArray) (n : Nat) : Bytes (bytesW b n) := by
  intro x hx
  simp only [bytesW, List.mem_map] at hx
  obtain ⟨i, _, rfl⟩ := hx
  have := (byteAt b i).toNat_lt
  simp only [UInt8.toNat_toUInt32]
  omega

theorem getD_leVal : ∀ (l : List UInt32) (i : Nat), Bytes l → i < l.length →
    (l.getD i 0).toNat = leVal l / 256 ^ i % 256
  | [], i, _, h => by simp at h
  | y :: ys, i, hb, hi => by
    have hy : y.toNat < 256 := hb y (List.mem_cons_self ..)
    cases i with
    | zero => simp [leVal, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hy]
    | succ i =>
      simp only [List.getD_cons_succ, leVal]
      rw [getD_leVal ys i (fun z hz => hb z (List.mem_cons_of_mem _ hz)) (by simpa using hi),
        Nat.pow_succ, Nat.mul_comm (256 ^ i), ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hy, Nat.zero_add]

/-- Bytes (one per word, little-endian) reversed are the big-endian encoding of their value. -/
theorem wordsBytes_rev (bl : List UInt32) (hb : Bytes bl) :
    wordsBytes bl.reverse = beN bl.length (leVal bl) := by
  apply ByteArray.ext
  simp only [wordsBytes, beN]
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [List.getElem_toArray, List.getElem_map, Array.getElem_ofFn, List.getElem_reverse]
    have hi : i < bl.length := by simpa using h1
    have := getD_leVal bl (bl.length - 1 - i) hb (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some] at this
    apply UInt8.toNat_inj.mp
    rw [UInt32.toNat_toUInt8, this, Nat.toUInt8_eq, UInt8.toNat_ofNat', Nat.mod_mod]

/-! ## The code -/

section Code
variable {m : Type → Type} [Monad m] {W : Type} [Word W] [Machine m W]

/-- Big-endian bytes (one per word) to digits. -/
def ofBE (bs : List W) : m (List W) := packLE bs.reverse

/-- The secp256r1 private scalar `decodeBE rnd mod (n − 1) + 1` (`EC.p256Keygen`) from the 32
random bytes: `2²⁵⁶ < 2(n − 1)`, so the reduction is one masked subtraction. -/
def keyScalar (bs : List W) : m (List W) := do
  let d ← ofBE bs
  let r ← condSub d (litRow (digitsOf 8 (EC.P256.n - 1)))
  let s ← addRow r (litRow (digitsOf 8 1)) (Word.lit 0)
  pure s.1

/-- A public affine point `(x, y)` as a Jacobian point `(x, y, 1)` on digits. -/
def ofAffD (x y : Nat) : m (JP W) :=
  ofAffP FP256 (litRow (digitsOf 8 x)) (litRow (digitsOf 8 y))

/-- `k · (x, y)` on P-256 for the scalar digits `kd`, to affine (mask "∞", plain x, plain y). -/
def p256MulD (kd : List W) (qx qy : Nat) : m (W × List W × List W) := do
  let Q ← ofAffD qx qy
  let R ← smulP FP256 EC.P256.a 256 kd Q
  affP FP256 R

/-- Plain digits to big-endian bytes (one per word). -/
def toBE (x : List W) : m (List W) := do
  let b ← unpackLE x
  pure b.reverse

/-- The secp256r1 key share of the random bytes: mask "∞", the bytes of x and of y. -/
def p256PubM (bs : List W) : m (W × List W × List W) := do
  let k ← keyScalar bs
  let r ← p256MulD k EC.P256.gx EC.P256.gy
  let xb ← toBE r.2.1
  let yb ← toBE r.2.2
  pure (r.1, xb, yb)

/-- `d·G` to affine bytes for scalar digits `kd`: mask "∞", the bytes of x and of y. -/
def p256PubOfDigits (kd : List W) : m (W × List W × List W) := do
  let r ← p256MulD kd EC.P256.gx EC.P256.gy
  let xb ← toBE r.2.1
  let yb ← toBE r.2.2
  pure (r.1, xb, yb)

/-- The secp256r1 shared secret for the random bytes and the peer's (validated) point. -/
def p256SharedM (bs : List W) (qx qy : Nat) : m (W × List W) := do
  let k ← keyScalar bs
  let r ← p256MulD k qx qy
  let xb ← toBE r.2.1
  pure (r.1, xb)

end Code

/-- The secp256r1 key share sent in key_share, from the 32 private random bytes (what the client
and server run; equal to `(p256Keygen rnd).2`, `p256PublicCT_eq`). -/
def _root_.LeanTLS.EC.p256PublicCT (rnd : ByteArray) : ByteArray :=
  if rnd.size ≠ 32 then (EC.p256Keygen rnd).2 else
  let r := Id.run (p256PubM (bytesW rnd 32))
  if r.1 = 0 then u8 4 ++ wordsBytes r.2.1 ++ wordsBytes r.2.2 else ByteArray.empty

/-- The secp256r1 shared secret (what the client and server run; equal to
`p256Shared (p256Keygen rnd).1 peer`, `p256SharedCT_eq`). -/
def _root_.LeanTLS.EC.p256SharedCT (rnd peer : ByteArray) : Option ByteArray :=
  if rnd.size ≠ 32 then EC.p256Shared (EC.p256Keygen rnd).1 peer else
  match EC.P256.decodePoint peer with
  | none => none
  | some q =>
    let r := Id.run (p256SharedM (bytesW rnd 32) q.1 q.2.1)
    if r.1 = 0 then some (wordsBytes r.2) else none

/-! ## Proofs -/

section Specs
variable {m : Type → Type} [Monad m] [Tick m] [Run m]

theorem P256_n_val : EC.P256.n = 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551 := rfl

theorem keyScalar_spec (bs : List UInt32) (hl : bs.length = 32) (hb : Bytes bs) :
    (Run.run (keyScalar bs : m _)).length = 8 ∧
    val (Run.run (keyScalar bs : m _)) = leVal bs.reverse % (EC.P256.n - 1) + 1 := by
  have hb' : Bytes bs.reverse := fun x hx => hb x (List.mem_reverse.mp hx)
  obtain ⟨pl, pv⟩ := packLE_spec (m := m) 8 bs.reverse (by simp [hl]) hb'
  simp only [keyScalar, ofBE, Run.run_bind, Run.run_pure, litRow_u32, lit_u32]
  generalize Run.run (packLE bs.reverse : m _) = d at pl pv
  have hq : (digitsOf 8 (EC.P256.n - 1)).length = d.length := by rw [digitsOf_len, pl]
  obtain ⟨cl, cv⟩ := condSub_spec (m := m) d _ hq
  generalize Run.run (condSub d (digitsOf 8 (EC.P256.n - 1)) : m _) = r at cl cv
  have hvq : val (digitsOf 8 (EC.P256.n - 1)) = EC.P256.n - 1 := by
    rw [val_digitsOf]; exact Nat.mod_eq_of_lt (by decide +kernel)
  have hd := val_lt d
  rw [pl] at hd
  rw [hvq, pv] at cv
  rw [pv] at hd
  rw [show (4294967296 : Nat) ^ 8 =
    115792089237316195423570985008687907853269984665640564039457584007913129639936 by rfl] at hd
  have hr : val r = leVal bs.reverse % (EC.P256.n - 1) := by
    rw [cv, P256_n_val]
    split <;> omega
  have hrl : r.length = 8 := by rw [cl, pl]
  obtain ⟨av, ac⟩ := addRow_spec (m := m) r (digitsOf 8 1) 0 (by simp [digitsOf_len, hrl]) (by decide)
  refine ⟨by rw [addRow_len, hrl], ?_⟩
  rw [val_digitsOf, hrl] at av
  have : (Run.run (addRow r (digitsOf 8 1) 0 : m _)).2.toNat = 0 := by
    rw [hr, P256_n_val] at av
    have := Nat.mod_lt (leVal bs.reverse) (show 0xffffffff00000000ffffffffffffffffbce6faada7179e84f3b9cac2fc632551 - 1 > 0 by decide)
    simp only [UInt32.toNat_zero] at av
    omega
  rw [this, hr] at av
  simpa using av

theorem ofAffD_rel (x y : Nat) (hx : x < EC.P256.p) (hy : y < EC.P256.p) :
    PRel FP256 (Run.run (ofAffD x y : m _)) (x, y, 1) := by
  have hb : EC.P256.p < (4294967296 : Nat) ^ 8 := by decide +kernel
  have vx : val (digitsOf 8 x) = x := by rw [val_digitsOf]; exact Nat.mod_eq_of_lt (Nat.lt_trans hx hb)
  have vy : val (digitsOf 8 y) = y := by rw [val_digitsOf]; exact Nat.mod_eq_of_lt (Nat.lt_trans hy hb)
  have wx : FP256.WF (digitsOf 8 x) := ⟨by rw [digitsOf_len, FP256_n], by rw [vx]; exact hx⟩
  have wy : FP256.WF (digitsOf 8 y) := ⟨by rw [digitsOf_len, FP256_n], by rw [vy]; exact hy⟩
  obtain ⟨w1, v1⟩ := ofPlain_spec (m := m) FP256 FP256_ok _ wx
  obtain ⟨w2, v2⟩ := ofPlain_spec (m := m) FP256 FP256_ok _ wy
  simp only [ofAffD, ofAffP, Run.run_bind, Run.run_pure, litRow_u32]
  exact ⟨w1, w2, c_wf_const FP256 FP256_ok 1, by rw [v1, vx], by rw [v2, vy],
    by rw [(fconst_spec FP256 FP256_ok 1).2]; exact Nat.mod_eq_of_lt (by decide +kernel)⟩

theorem p256MulD_spec (kd : List UInt32) (x y : Nat) (hx : x < EC.P256.p) (hy : y < EC.P256.p) :
    (Run.run (p256MulD kd x y : m _)).1 = maskOf ((EC.P256.smulFixed (val kd) (x, y, 1)).2.2 == 0) ∧
    (Run.run (p256MulD kd x y : m _)).2.1.length = 8 ∧ (Run.run (p256MulD kd x y : m _)).2.2.length = 8 ∧
    EC.P256.toAffine (EC.P256.smulFixed (val kd) (x, y, 1)) =
      (if (EC.P256.smulFixed (val kd) (x, y, 1)).2.2 == 0 then none else
        some (val (Run.run (p256MulD kd x y : m _)).2.1, val (Run.run (p256MulD kd x y : m _)).2.2)) := by
  have hQ := ofAffD_rel (m := m) x y hx hy
  have hS := smulP_sim (m := m) FP256 EC.P256 FP256_ok FP256_p kd _ _ hQ
  rw [EC.p256_bits] at hS
  have hA := affP_sim (m := m) FP256 FP256_ok EC.P256 FP256_p _ _ hS
  rw [FP256_n] at hA
  simp only [p256MulD, Run.run_bind]
  exact hA

theorem toBE_bytes (x : List UInt32) :
    wordsBytes (Run.run (toBE x : m _)) = beN (4 * x.length) (val x) := by
  obtain ⟨l, b, v⟩ := unpackLE_spec (m := m) x
  simp only [toBE, Run.run_bind, Run.run_pure]
  rw [wordsBytes_rev _ b, l, v]

end Specs

theorem maskOf_eq_zero (b : Bool) : (maskOf b = 0) ↔ b = false := by cases b <;> decide

theorem P256_G : EC.P256.G = (EC.P256.gx, EC.P256.gy, 1) := rfl

theorem p256Keygen_fst (rnd : ByteArray) :
    (EC.p256Keygen rnd).1 = decodeBE rnd % (EC.P256.n - 1) + 1 := by
  unfold EC.p256Keygen; dsimp only; split <;> rfl

theorem toBE_bytes_id (x : List UInt32) :
    wordsBytes (Id.run (toBE x)) = beN (4 * x.length) (val x) := toBE_bytes (m := Id) x

/-- **The secp256r1 key share the binaries send is `p256Keygen`'s**, for every input. -/
theorem _root_.LeanTLS.EC.p256PublicCT_eq (rnd : ByteArray) :
    EC.p256PublicCT rnd = (EC.p256Keygen rnd).2 := by
  unfold EC.p256PublicCT
  split
  · rfl
  · rename_i hs
    have hs : rnd.size = 32 := by omega
    obtain ⟨kl, kv⟩ := keyScalar_spec (m := Id) _ (by simp [bytesW]) (bytesW_bytes rnd 32)
    rw [← decodeBE_leVal rnd 32 hs] at kv
    obtain ⟨h1, h2, h3, h4⟩ := p256MulD_spec (m := Id) (Run.run (keyScalar (bytesW rnd 32) : Id _))
      EC.P256.gx EC.P256.gy (by decide +kernel) (by decide +kernel)
    rw [kv] at h1 h4
    rw [← run_id]
    simp only [p256PubM, Run.run_bind, Run.run_pure]
    simp only [run_id] at h1 h2 h3 h4 ⊢
    rw [h1]
    unfold EC.p256Keygen
    simp only [P256_G]
    rw [h4]
    generalize (EC.P256.smulFixed (decodeBE rnd % (EC.P256.n - 1) + 1) (EC.P256.gx, EC.P256.gy, 1)).2.2 = Z
    by_cases hz : Z = 0
    · simp [hz, maskOf]
    · simp only [hz, maskOf, beq_iff_eq, decide_false, Bool.false_eq_true, ↓reduceIte,
        EC.Curve.encodePoint, toBE_bytes_id, h2, h3]
      rfl

/-- **The secp256r1 shared secret the binaries compute is `p256Shared`'s**, for every input. -/
theorem _root_.LeanTLS.EC.p256SharedCT_eq (rnd peer : ByteArray) :
    EC.p256SharedCT rnd peer = EC.p256Shared (EC.p256Keygen rnd).1 peer := by
  unfold EC.p256SharedCT
  split
  · rfl
  · rename_i hs
    have hs : rnd.size = 32 := by omega
    unfold EC.p256Shared
    rw [p256Keygen_fst]
    cases hq : EC.P256.decodePoint peer with
    | none => rfl
    | some q =>
      obtain ⟨x, y, rfl, hon, -, -⟩ := EC.P256.decodePoint_sound peer q hq
      have hxy : x < EC.P256.p ∧ y < EC.P256.p := by
        simp only [EC.Curve.onCurve, Bool.and_eq_true, decide_eq_true_eq] at hon
        exact ⟨hon.1.1, hon.1.2⟩
      obtain ⟨kl, kv⟩ := keyScalar_spec (m := Id) _ (by simp [bytesW]) (bytesW_bytes rnd 32)
      rw [← decodeBE_leVal rnd 32 hs] at kv
      obtain ⟨h1, h2, h3, h4⟩ := p256MulD_spec (m := Id) (Run.run (keyScalar (bytesW rnd 32) : Id _))
        x y hxy.1 hxy.2
      rw [kv] at h1 h4
      simp only [Option.bind_eq_bind, Option.bind]
      rw [← run_id]
      simp only [p256SharedM, Run.run_bind, Run.run_pure]
      simp only [run_id] at h1 h2 h3 h4 ⊢
      rw [h1, h4]
      generalize (EC.P256.smulFixed (decodeBE rnd % (EC.P256.n - 1) + 1) (x, y, 1)).2.2 = Z
      by_cases hz : Z = 0
      · simp [hz, maskOf]
      · simp only [hz, maskOf, beq_iff_eq, decide_false, Bool.false_eq_true, ↓reduceIte,
          toBE_bytes_id, h2, Option.pure_def]

/-- The public point of a long-term P-256 key `d` (`Sign.ecPub`): `d·G` on fixed-width digits.
`d` is held as a `Nat` (`Sign.PrivKey.ec`); its conversion to digits is the one `Nat`
operation on it (time depending only on `d`). -/
def _root_.LeanTLS.EC.p256PubOfScalar (d : Nat) : Option ByteArray :=
  if d < 2 ^ 256 then
    let r := Id.run (p256PubOfDigits (digitsOf 8 d))
    if r.1 = 0 then some (u8 4 ++ wordsBytes r.2.1 ++ wordsBytes r.2.2) else none
  else (EC.P256.toAffine (EC.P256.smulFixed d EC.P256.G)).map fun (x, y) => EC.P256.encodePoint x y

theorem _root_.LeanTLS.EC.p256PubOfScalar_eq (d : Nat) :
    EC.p256PubOfScalar d =
      (EC.P256.toAffine (EC.P256.smulFixed d EC.P256.G)).map fun (x, y) => EC.P256.encodePoint x y := by
  unfold EC.p256PubOfScalar
  split
  · rename_i hd
    have hv : val (digitsOf 8 d) = d := by
      rw [val_digitsOf]; exact Nat.mod_eq_of_lt (by simpa using hd)
    obtain ⟨h1, h2, h3, h4⟩ := p256MulD_spec (m := Id) (digitsOf 8 d)
      EC.P256.gx EC.P256.gy (by decide +kernel) (by decide +kernel)
    rw [hv] at h1 h4
    simp only [P256_G]
    rw [← run_id]
    simp only [p256PubOfDigits, Run.run_bind, Run.run_pure]
    simp only [run_id] at h1 h2 h3 h4 ⊢
    rw [h1, h4]
    generalize (EC.P256.smulFixed d (EC.P256.gx, EC.P256.gy, 1)).2.2 = Z
    by_cases hz : Z = 0
    · simp [hz, maskOf]
    · simp only [hz, maskOf, beq_iff_eq, decide_false, Bool.false_eq_true, ↓reduceIte,
        EC.Curve.encodePoint, toBE_bytes_id, h2, h3, Option.map_some]
      rfl
  · rfl

/-! ## Events: the same for every secret -/

theorem ofAffD_len (x y : Nat) : PLen FP256 (ofAffD x y : Rec _).val := by
  simp only [PLen, ofAffD, ofAffP, ofPlain, Rec.bind_val', Rec.pure_val', r_mul_len, fconst_len,
    and_self]

/-- The events of `p256MulD` (`k·Q` and the conversion to affine). -/
noncomputable def p256MulEvs : List Ev := (p256MulD (List.replicate 8 (0 : UInt32)) 0 0 : Rec _).evs

theorem ofAffD_evs (x y : Nat) :
    (ofAffD x y : Rec (JP UInt32)).evs = montMulEvs FP256.n 8 ++ montMulEvs FP256.n 8 := by
  simp only [ofAffD, ofAffP, ofPlain, Rec.bind_evs', Rec.bind_val', Rec.pure_evs', fmul_evs,
    litRow_u32, digitsOf_len, List.append_nil, List.append_assoc]

set_option maxRecDepth 100000 in
theorem p256MulD_evs' (kd : List UInt32) (x y : Nat) : (p256MulD kd x y : Rec _).evs =
    montMulEvs FP256.n 8 ++ montMulEvs FP256.n 8 ++
      ((List.replicate 256 (.op "bit" :: stepEvs FP256 EC.P256.a)).flatten ++ affEvs FP256) := by
  simp only [p256MulD, Rec.bind_evs', Rec.bind_val', ofAffD_evs]
  rw [smulP_evs FP256 _ _ _ _ (ofAffD_len x y), affP_evs FP256 _ (smulP_len FP256 _ _ _ _ (ofAffD_len x y))]

/-- The fixed events of a P-256 multiplication: two conversions into Montgomery form, 256
identical steps (a bit mask, a double, an add, selects), and the conversion to affine. -/
theorem p256MulEvs_eq : p256MulEvs = montMulEvs FP256.n 8 ++ montMulEvs FP256.n 8 ++
    ((List.replicate 256 (.op "bit" :: stepEvs FP256 EC.P256.a)).flatten ++ affEvs FP256) :=
  p256MulD_evs' _ _ _

/-- **The trace of a P-256 scalar multiplication does not depend on the scalar or the point**
(for every scalar digit list, every public point). -/
theorem p256MulD_evs (kd : List UInt32) (x y : Nat) : (p256MulD kd x y : Rec _).evs = p256MulEvs := by
  rw [p256MulD_evs', p256MulEvs_eq]

/-- **The binaries' P-256 multiplication returns what the recorded run returns**: the same
infinity mask, and for a finite result the same coordinates. -/
theorem p256MulD_run_eq (kd : List UInt32) (x y : Nat) (hx : x < EC.P256.p) (hy : y < EC.P256.p) :
    (Id.run (p256MulD kd x y)).1 = (p256MulD (m := Rec) kd x y).val.1 ∧
    ((Id.run (p256MulD kd x y)).1 = 0 →
      Id.run (p256MulD kd x y) = (p256MulD (m := Rec) kd x y).val) := by
  obtain ⟨a1, a2, a3, a4⟩ := p256MulD_spec (m := Id) kd x y hx hy
  obtain ⟨b1, b2, b3, b4⟩ := p256MulD_spec (m := Rec) kd x y hx hy
  simp only [run_id] at a1 a2 a3 a4
  simp only [run_rec] at b1 b2 b3 b4
  refine ⟨a1.trans b1.symm, fun h0 => ?_⟩
  rw [a1] at h0
  have hz : ((EC.P256.smulFixed (val kd) (x, y, 1)).2.2 == 0) = false := by
    cases hb : ((EC.P256.smulFixed (val kd) (x, y, 1)).2.2 == 0)
    · rfl
    · rw [hb] at h0; exact absurd h0 (by decide)
  rw [hz] at a4 b4
  simp only [Bool.false_eq_true, ↓reduceIte] at a4 b4
  rw [a4] at b4
  simp only [Option.some.injEq, Prod.mk.injEq] at b4
  exact Prod.ext (a1.trans b1.symm)
    (Prod.ext (val_inj _ _ (a2.trans b2.symm) b4.1) (val_inj _ _ (a3.trans b3.symm) b4.2))

theorem packLE_shape : ∀ (k : Nat) (l : List UInt32), l.length = 4 * k →
    (packLE l : Rec _).evs = List.replicate k (.op "pack") ∧ (packLE l : Rec _).val.length = k
  | 0, [], _ => ⟨rfl, rfl⟩
  | 0, _ :: _, hl => by simp at hl
  | k + 1, b0 :: b1 :: b2 :: b3 :: rest, hl => by
    have ih := packLE_shape k rest (by simp at hl; omega)
    simp only [packLE, Rec.bind_evs', Rec.bind_val', Rec.pure_evs', Rec.pure_val', evs_pack, ih.1, ih.2,
      List.length_cons, List.append_nil, List.replicate_succ, List.cons_append, List.nil_append, and_self]
  | k + 1, [], hl => by simp at hl
  | k + 1, [_], hl => by simp at hl; omega
  | k + 1, [_, _], hl => by simp at hl; omega
  | k + 1, [_, _, _], hl => by simp at hl; omega

/-- The events of the secp256r1 scalar derivation from the random bytes. -/
noncomputable def keyScalarEvs : List Ev := (keyScalar (List.replicate 32 (0 : UInt32)) : Rec _).evs

theorem keyScalar_evs (bs : List UInt32) (h : bs.length = 32) :
    (keyScalar bs : Rec _).evs = keyScalarEvs := by
  have key : ∀ bs : List UInt32, bs.length = 32 → (keyScalar bs : Rec _).evs =
      List.replicate 8 (.op "pack") ++ (condSubEvs 8 ++ List.replicate 8 (.op "adc")) := by
    intro bs h
    obtain ⟨pe, pl⟩ := packLE_shape 8 bs.reverse (by simp [h])
    have cl := condSub_len (m := Rec) (packLE bs.reverse : Rec _).val (litRow (digitsOf 8 (EC.P256.n - 1)))
    simp only [run_rec] at cl
    simp only [keyScalar, ofBE, Rec.bind_evs', Rec.bind_val', Rec.pure_evs', pe, condSub_evs, pl,
      addRow_evs, cl, List.append_nil]
  rw [keyScalarEvs, key _ h, key _ (by simp)]

/-! ## What the binaries run, and its events -/

/-- **The key share is computed by the digit code** (for the 32 random bytes the binaries draw);
a change to `EC.p256PublicCT` that bypasses `p256PubM` breaks this statement. -/
theorem p256PublicCT_def (rnd : ByteArray) (h : rnd.size = 32) :
    EC.p256PublicCT rnd = (let r := Id.run (p256PubM (bytesW rnd 32))
      if r.1 = 0 then u8 4 ++ wordsBytes r.2.1 ++ wordsBytes r.2.2 else ByteArray.empty) := by
  unfold EC.p256PublicCT
  rw [if_neg (fun h' => h' h)]

/-- **The shared secret is computed by the digit code** (the peer's point is public). -/
theorem p256SharedCT_def (rnd peer : ByteArray) (h : rnd.size = 32) :
    EC.p256SharedCT rnd peer = (match EC.P256.decodePoint peer with
      | none => none
      | some q =>
        let r := Id.run (p256SharedM (bytesW rnd 32) q.1 q.2.1)
        if r.1 = 0 then some (wordsBytes r.2) else none) := by
  unfold EC.p256SharedCT
  rw [if_neg (fun h' => h' h)]

/-- The events of the key share: scalar derivation, multiplication, two coordinates to bytes. -/
theorem p256PubM_evs (bs : List UInt32) (h : bs.length = 32) :
    (p256PubM bs : Rec _).evs = keyScalarEvs ++ (p256MulEvs ++
      (List.replicate 32 (.op "byte") ++ List.replicate 32 (.op "byte"))) := by
  obtain ⟨-, l2, l3, -⟩ := p256MulD_spec (m := Rec) (keyScalar bs : Rec _).val EC.P256.gx EC.P256.gy
    (by decide +kernel) (by decide +kernel)
  simp only [run_rec] at l2 l3
  simp only [p256PubM, toBE, Rec.bind_evs', Rec.bind_val', Rec.pure_evs', keyScalar_evs bs h,
    p256MulD_evs, unpackLE_evs, l2, l3, List.append_nil]

/-- The events of the shared secret, for every scalar and every public point. -/
theorem p256SharedM_evs (bs : List UInt32) (h : bs.length = 32) (x y : Nat) (hx : x < EC.P256.p)
    (hy : y < EC.P256.p) :
    (p256SharedM bs x y : Rec _).evs = keyScalarEvs ++ (p256MulEvs ++ List.replicate 32 (.op "byte")) := by
  obtain ⟨-, l2, -, -⟩ := p256MulD_spec (m := Rec) (keyScalar bs : Rec _).val x y hx hy
  simp only [run_rec] at l2
  simp only [p256SharedM, toBE, Rec.bind_evs', Rec.bind_val', Rec.pure_evs', keyScalar_evs bs h,
    p256MulD_evs, unpackLE_evs, l2, List.append_nil]

end LeanTLS.CT
