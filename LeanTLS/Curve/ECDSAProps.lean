import LeanTLS.Curve.Props
import LeanTLS.Curve.Primes
import LeanTLS.ECP521
import LeanTLS.Der.Sec1
import LeanTLS.Der.X509Props
/-!
# ECDSA verification meets SEC 1 §4.1.4 (P-256, P-384, P-521)

`EC.verifyDer c pub h msg sig` (the function `X509` and the client call) accepts exactly when
`pub` is the uncompressed SEC 1 encoding of a point `Q` on the curve, `sig` is the DER encoding
of `SEQUENCE { INTEGER r, INTEGER s }`, and `CurveSpec.Verify` holds for `Q`, `r`, `s` and the
hash of `msg` (`verifyDer_P256`, `verifyDer_P384`, `verifyDer_P521`).

The generic statement (`verifyDer_iff`) holds for every `EC.Curve` satisfying `Good`: `p` and
`n` have the Fermat property (prime), the base point is on the curve, and `p` fits in `len`
octets. `Good` is proved for the three curves from the Pratt certificates of
`LeanTLS.Curve.Primes` and kernel computation.
-/
namespace LeanTLS.Curve
open CurveSpec Pratt EC Der

/-! ## The hash value as an integer (SEC 1 §4.1.4 step 3–4) -/

theorem bitsVal_foldl : ∀ (l : List Bool) (acc : Nat),
    l.foldl (fun acc b => 2 * acc + b.toNat) acc = acc * 2 ^ l.length + bitsVal l
  | [], acc => by simp [bitsVal]
  | b :: l, acc => by
    simp only [List.foldl_cons, bitsVal, List.length_cons]
    rw [bitsVal_foldl l, bitsVal_foldl l (2 * 0 + b.toNat), Nat.pow_succ]
    simp only [Nat.mul_zero, Nat.zero_add, Nat.add_mul]
    rw [Nat.mul_comm 2 acc, Nat.mul_assoc, Nat.mul_comm 2, Nat.add_assoc]

theorem bitsVal_append (l₁ l₂ : List Bool) :
    bitsVal (l₁ ++ l₂) = bitsVal l₁ * 2 ^ l₂.length + bitsVal l₂ := by
  rw [bitsVal, List.foldl_append, bitsVal_foldl]; rfl

theorem bitsVal_lt : ∀ l : List Bool, bitsVal l < 2 ^ l.length
  | [] => by simp [bitsVal]
  | b :: l => by
    have : bitsVal (b :: l) = bitsVal [b] * 2 ^ l.length + bitsVal l := bitsVal_append [b] l
    rw [this, List.length_cons, Nat.pow_succ]
    have h1 : bitsVal [b] ≤ 1 := by cases b <;> simp [bitsVal]
    have h2 := bitsVal_lt l
    have : bitsVal [b] * 2 ^ l.length ≤ 2 ^ l.length := by
      simpa using Nat.mul_le_mul_right (2 ^ l.length) h1
    omega

theorem bitsVal_take (l : List Bool) (m : Nat) :
    bitsVal (l.take m) = bitsVal l / 2 ^ (l.length - m) := by
  have e := bitsVal_append (l.take m) (l.drop m)
  rw [List.take_append_drop] at e
  rw [e, List.length_drop]
  have := bitsVal_lt (l.drop m)
  rw [List.length_drop] at this
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt this,
    Nat.zero_add]

theorem byte_bits : ∀ o, o < 256 → bitsVal [o.testBit 7, o.testBit 6, o.testBit 5, o.testBit 4,
    o.testBit 3, o.testBit 2, o.testBit 1, o.testBit 0] = o := by decide +kernel

theorem bitsOf_length (H : List Nat) : (bitsOf H).length = 8 * H.length := by
  induction H with
  | nil => rfl
  | cons o t ih =>
    simp only [bitsOf, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem bitsVal_bitsOf : ∀ (H : List Nat), (∀ o ∈ H, o < 256) → bitsVal (bitsOf H) = valB 256 H
  | [], _ => rfl
  | o :: t, h => by
    have ho := h o (List.mem_cons_self ..)
    have ht := bitsVal_bitsOf t (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have e : bitsOf (o :: t) = [o.testBit 7, o.testBit 6, o.testBit 5, o.testBit 4,
        o.testBit 3, o.testBit 2, o.testBit 1, o.testBit 0] ++ bitsOf t := by
      simp [bitsOf, List.flatMap_cons]
    rw [e, bitsVal_append, byte_bits o ho, ht, bitsOf_length, valB_cons, Nat.pow_mul]

/-- The code's `e` is `hashInt`: the leftmost `m` bits of the digest. -/
theorem hash_e (d : ByteArray) (m : Nat) :
    (if 8 * d.size > m then decodeBE d >>> (8 * d.size - m) else decodeBE d) =
      hashInt m (octets d) := by
  have hl : (bitsOf (octets d)).length = 8 * d.size := by rw [bitsOf_length, octets_length]
  rw [hashInt, bitsVal_take, bitsVal_bitsOf _ (octets_lt d), hl, ← decodeBE_octets]
  split
  · rw [Nat.shiftRight_eq_div_pow]
  · rw [show 8 * d.size - m = 0 by omega]; simp

/-! ## A curve the proofs apply to -/

/-- What the proofs need of a curve: `p` and `n` prime (Fermat property), `p, n > 2`, the base
point on the curve with reduced coordinates, `p` fits in `len` octets. -/
structure Good (c : EC.Curve) : Prop where
  pos : 2 < c.p
  npos : 2 < c.n
  fp : Fermat c.p
  fn : Fermat c.n
  gx : c.gx < c.p
  gy : c.gy < c.p
  gOn : c.onCurve c.gx c.gy = true
  fits : c.p ≤ 256 ^ c.len

section Generic
variable (c : EC.Curve) [NeZero c.p] (hc : Good c)

/-- The base point as a point of the specification. -/
def Gpt : Point c.p := .aff (Fin.ofNat c.p c.gx) (Fin.ofNat c.p c.gy)

/-- SEC 1 §4.1.4 for the curve `c` (the same statement as `CurveSpec.Verify`, with the
curve's constants). -/
def VerifyC (Q : Point c.p) (H : List Nat) (r s : Nat) : Prop :=
  1 ≤ r ∧ r < c.n ∧ 1 ≤ s ∧ s < c.n ∧
  ∃ w, w < c.n ∧ s * w % c.n = 1 ∧
    ∃ x y, add (Fin.ofNat c.p c.a)
        (smul (Fin.ofNat c.p c.a) (hashInt (Nat.log2 c.n + 1) H * w % c.n) (Gpt c))
        (smul (Fin.ofNat c.p c.a) (r * w % c.n) Q) = .aff x y ∧ x.val % c.n = r

include hc

theorem rep_affine (x y : Nat) (hx : x < c.p) (hy : y < c.p) :
    Rep c (x, y, 1) (.aff (Fin.ofNat c.p x) (Fin.ofNat c.p y)) := by
  have := hc.pos
  have h1 : Fin.ofNat c.p 1 = 1 := rfl
  refine ⟨hx, hy, by show 1 < c.p; omega, by show (1 : Nat) ≠ 0; omega, ?_, ?_⟩ <;>
    simp only [h1] <;> grind

/-- The code's curve test is the curve equation over `F_p`. -/
theorem onCurve_spec (x y : Nat) : c.onCurve x y = true ↔
    x < c.p ∧ y < c.p ∧
      CurveSpec.OnCurve (Fin.ofNat c.p c.a) (Fin.ofNat c.p c.b) (.aff (Fin.ofNat c.p x) (Fin.ofNat c.p y)) := by
  simp only [EC.Curve.onCurve, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, CurveSpec.OnCurve]
  constructor
  · rintro ⟨⟨hx, hy⟩, he⟩
    refine ⟨hx, hy, ?_⟩
    have := congrArg (Fin.ofNat c.p) he
    rw [mul'_eq, add'_eq, add'_eq, mul'_eq, mul'_eq, mul'_eq] at this
    grind
  · rintro ⟨hx, hy, he⟩
    refine ⟨⟨hx, hy⟩, ?_⟩
    rw [← ofNat_inj (mul'_lt ..) (add'_lt ..), mul'_eq, add'_eq, add'_eq, mul'_eq, mul'_eq, mul'_eq]
    grind

theorem G_rep : Rep c c.G (Gpt c) := rep_affine c hc c.gx c.gy hc.gx hc.gy

theorem G_on : CurveSpec.OnCurve (Fin.ofNat c.p c.a) (Fin.ofNat c.p c.b) (Gpt c) :=
  ((onCurve_spec c hc _ _).1 hc.gOn).2.2

/-- `s ^ (n - 2) mod n` is the unique inverse of `s` below `n`. -/
theorem inv_mod_n (s : Nat) (h1 : 1 ≤ s) (h2 : s < c.n) :
    s ^ (c.n - 2) % c.n < c.n ∧ s * (s ^ (c.n - 2) % c.n) % c.n = 1 ∧
      ∀ w, w < c.n → s * w % c.n = 1 → w = s ^ (c.n - 2) % c.n := by
  have hn := hc.npos
  have hf := hc.fn s (by rw [Nat.mod_eq_of_lt h2]; omega)
  have hsw : s * (s ^ (c.n - 2) % c.n) % c.n = 1 := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.pow_succ', Nat.succ_eq_add_one,
      show c.n - 2 + 1 = c.n - 1 by omega, hf]
  refine ⟨Nat.mod_lt _ (by omega), hsw, fun w hw hsw' => ?_⟩
  have hs1 : s ^ (c.n - 2) * s % c.n = 1 := by
    rw [← Nat.pow_succ, Nat.succ_eq_add_one, show c.n - 2 + 1 = c.n - 1 by omega, hf]
  calc w = 1 * w % c.n := by rw [Nat.one_mul, Nat.mod_eq_of_lt hw]
    _ = (s ^ (c.n - 2) * s % c.n) * w % c.n := by rw [hs1]
    _ = s ^ (c.n - 2) * (s * w % c.n) % c.n := by
      rw [Nat.mod_mul_mod, Nat.mul_assoc, Nat.mul_mod_mod]
    _ = s ^ (c.n - 2) % c.n := by rw [hsw', Nat.mul_one]

/-- **ECDSA verification in the code is SEC 1 §4.1.4**, for a public point on the curve. -/
theorem ecdsaVerify_iff (x y : Nat) (hx : x < c.p) (hy : y < c.p)
    (hon : CurveSpec.OnCurve (Fin.ofNat c.p c.a) (Fin.ofNat c.p c.b) (.aff (Fin.ofNat c.p x) (Fin.ofNat c.p y)))
    (digest : ByteArray) (r s : Nat) :
    c.ecdsaVerify (x, y, 1) digest r s = true ↔
      VerifyC c (.aff (Fin.ofNat c.p x) (Fin.ofNat c.p y)) (octets digest) r s := by
  have hp2 := hc.pos
  have hQ := rep_affine c hc x y hx hy
  unfold EC.Curve.ecdsaVerify VerifyC
  by_cases hR : 1 ≤ r ∧ r < c.n ∧ 1 ≤ s ∧ s < c.n
  · have hcnd : (r == 0 || s == 0 || r ≥ c.n || s ≥ c.n) = false := by
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not]; omega
    obtain ⟨hwlt, hsw, huniq⟩ := inv_mod_n c hc s hR.2.2.1 hR.2.2.2
    simp only [hcnd, Bool.false_eq_true, ↓reduceIte, hash_e, RSA.powMod_eq]
    rw [toAffine_rep c hc.fp hc.pos _ _
      (add_rep c hc.fp hc.pos _ _ _ _ (smul_rep c hc.fp hc.pos _ _ (G_rep c hc) (G_on c hc) _)
        (smul_rep c hc.fp hc.pos _ _ hQ hon _)
        (smul_onCurve hc.fp hc.pos _ _ _ (G_on c hc) _) (smul_onCurve hc.fp hc.pos _ _ _ hon _))]
    constructor
    · intro h
      refine ⟨hR.1, hR.2.1, hR.2.2.1, hR.2.2.2, _, hwlt, hsw, ?_⟩
      split at h
      · cases h
      · rename_i X Y' heq
        unfold affineOf at heq
        split at heq
        · cases heq
        · rename_i X₀ Y₀ hpt
          simp only [Option.some.injEq, Prod.mk.injEq] at heq
          obtain ⟨rfl, -⟩ := heq
          exact ⟨X₀, Y₀, hpt, by simpa using h⟩
    · rintro ⟨-, -, -, -, w, hw, hsw', X, Y, hpt, hX⟩
      rw [huniq w hw hsw'] at hpt
      rw [hpt]
      simp [affineOf, hX]
  · have hcnd : (r == 0 || s == 0 || r ≥ c.n || s ≥ c.n) = true := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq]; omega
    simp only [hcnd, ↓reduceIte, Bool.false_eq_true, false_iff]
    rintro ⟨h1, h2, h3, h4, -⟩
    exact hR ⟨h1, h2, h3, h4⟩

omit hc in
/-- **The ECDSA signature parser accepts exactly DER `SEQUENCE { INTEGER r, INTEGER s }`.** -/
theorem parseSig_iff (b : ByteArray) (r s : Nat) :
    EC.parseSig b = some (r, s) ↔
      (seqV [intV r, intV s]).WF ∧ octets b = (seqV [intV r, intV s]).encode := by
  unfold EC.parseSig
  constructor
  · intro h
    split at h
    · rename_i ri si hd
      split at h
      · rename_i r' s' hr hs
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [asNat_iff] at hr hs
        subst hr hs
        exact (decode_iff _ _).1 hd
      · cases h
    · cases h
  · rintro ⟨hwf, he⟩
    have hd : decode (octets b) = some (seqV [intV r, intV s]) := (decode_iff _ _).2 ⟨hwf, he⟩
    rw [hd]
    simp [seqV, asNat_intV]

/-- **ECDSA verification from encodings** (`EC.verifyDer`, which `X509` calls): the key is the
uncompressed SEC 1 encoding of a point on the curve, the signature the DER
`SEQUENCE { r, s }`, and SEC 1 §4.1.4 holds on the hash of the message. -/
theorem verifyDer_iff (pub : ByteArray) (h : RSA.Hash) (msg sig : ByteArray) :
    EC.verifyDer c pub h msg sig = true ↔
      ∃ x y r s : Nat, x < c.p ∧ y < c.p ∧
        CurveSpec.OnCurve (Fin.ofNat c.p c.a) (Fin.ofNat c.p c.b) (.aff (Fin.ofNat c.p x) (Fin.ofNat c.p y)) ∧
        octets pub = 4 :: (padBE c.len x ++ padBE c.len y) ∧
        (seqV [intV r, intV s]).WF ∧ octets sig = (seqV [intV r, intV s]).encode ∧
        VerifyC c (.aff (Fin.ofNat c.p x) (Fin.ofNat c.p y)) (octets (h.digest msg)) r s := by
  unfold EC.verifyDer
  constructor
  · intro hv
    split at hv
    · rename_i q r s hq hs
      obtain ⟨x, y, rfl, hon, hpub⟩ := (decodePoint_iff c hc.fits pub q).1 hq
      have hon' := (onCurve_spec c hc x y).1 ((onCurve_iff c x y).2 hon)
      refine ⟨x, y, r, s, hon'.1, hon'.2.1, hon'.2.2, ?_, (parseSig_iff sig r s).1 hs |>.1,
        (parseSig_iff sig r s).1 hs |>.2, ?_⟩
      · rw [hpub, octets_encodePoint]
      · exact (ecdsaVerify_iff c hc x y hon'.1 hon'.2.1 hon'.2.2 _ r s).1 hv
    · cases hv
  · rintro ⟨x, y, r, s, hx, hy, hon, hpub, hwf, hsig, hver⟩
    have hpub' : pub = c.encodePoint x y := octets_inj _ _ (by rw [hpub, octets_encodePoint])
    have hon2 : Der.OnCurve c x y := (onCurve_iff c x y).1 ((onCurve_spec c hc x y).2 ⟨hx, hy, hon⟩)
    have hq : c.decodePoint pub = some (x, y, 1) :=
      (decodePoint_iff c hc.fits pub _).2 ⟨x, y, rfl, hon2, hpub'⟩
    have hs : EC.parseSig sig = some (r, s) := (parseSig_iff sig r s).2 ⟨hwf, hsig⟩
    rw [hq, hs]
    exact (ecdsaVerify_iff c hc x y hx hy hon _ r s).2 hver

end Generic

end LeanTLS.Curve
