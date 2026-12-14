import LeanTLS.EC
import LeanTLS.Der.Props
/-!
# SEC1 elliptic-curve points: decoding is sound and complete

SEC 1 v2 §2.3.3–2.3.4 (uncompressed form only): a point `(x, y)` is the octet string
`04 ‖ X ‖ Y`, `X` and `Y` the `len`-octet big-endian field elements; decoding fails unless the
string has that form, `x, y < p` (§2.3.6: a field element is below `p`) and the point is on the
curve `y² = x³ + a·x + b (mod p)`. The point at infinity (the single octet `00`) and the
compressed forms are refused.

`decodePoint_iff`: `c.decodePoint b = some q ↔ ∃ x y, q = (x, y, 1) ∧ OnCurve c x y ∧
b = c.encodePoint x y` — every valid point decodes, only encodings of valid points decode, and
each valid point has exactly one accepted encoding. P-256 ECDH key shares (`EC.p256Shared`) and
the EC keys of certificates go through this function.
-/
namespace LeanTLS.Der

theorem decodeBE_octets (b : ByteArray) : decodeBE b = valB 256 (octets b) := by
  unfold decodeBE valB octets
  rw [← Array.foldl_toList, List.foldl_map]

theorem octets_extract (b : ByteArray) (i j : Nat) :
    octets (b.extract i j) = ((octets b).drop i).take (j - i) := by
  unfold octets
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_drop_take, List.map_take,
    List.map_drop]

theorem octets_append (a b : ByteArray) : octets (a ++ b) = octets a ++ octets b := by
  unfold octets; rw [ByteArray.data_append, Array.toList_append, List.map_append]

theorem octets_length (b : ByteArray) : (octets b).length = b.size := by
  unfold octets; rw [List.length_map, Array.length_toList]; rfl

theorem octets_lt (b : ByteArray) : ∀ x ∈ octets b, x < 256 := by
  intro x hx; simp only [octets, List.mem_map] at hx
  obtain ⟨u, _, rfl⟩ := hx; exact u.toNat_lt

theorem octets_inj (a b : ByteArray) (h : octets a = octets b) : a = b := by
  have hl : a.size = b.size := by rw [← octets_length, ← octets_length, h]
  apply ByteArray.ext
  apply Array.ext hl
  intro i h1 h2
  have := congrArg (fun l => l[i]?) h
  simp only [octets, List.getElem?_map, Array.getElem?_toList] at this
  rw [Array.getElem?_eq_getElem h1, Array.getElem?_eq_getElem h2] at this
  simp only [Option.map_some, Option.some.injEq] at this
  exact UInt8.toNat_inj.mp this

/-- The `n` low base-256 digits of `x`, most significant first. -/
def padBE : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => padBE n (x / 256) ++ [x % 256]

theorem padBE_length : ∀ n x, (padBE n x).length = n
  | 0, _ => rfl
  | n + 1, x => by simp [padBE, padBE_length n]

theorem valB_padBE : ∀ n x, valB 256 (padBE n x) = x % 256 ^ n
  | 0, x => by simp [padBE, valB]; omega
  | n + 1, x => by
    rw [padBE, valB_append, valB_padBE n, Nat.pow_succ', Nat.mod_mul, Nat.mul_comm]
    omega

theorem padBE_valB_rev : ∀ (r : List Nat), (∀ d ∈ r.reverse, d < 256) →
    padBE r.reverse.length (valB 256 r.reverse) = r.reverse
  | [], _ => rfl
  | d :: r, hl => by
    simp only [List.reverse_cons] at hl ⊢
    have ih := padBE_valB_rev r
    generalize r.reverse = l at ih hl
    have hd : d < 256 := hl d (by simp)
    rw [List.length_append, List.length_singleton, padBE, valB_append]
    have h1 : (valB 256 l * 256 + d) / 256 = valB 256 l := by omega
    have h2 : (valB 256 l * 256 + d) % 256 = d := by omega
    rw [h1, h2, ih (fun x hx => hl x (by simp [hx]))]

theorem padBE_valB (l : List Nat) (hl : ∀ d ∈ l, d < 256) : padBE l.length (valB 256 l) = l := by
  have := padBE_valB_rev l.reverse (by simpa using hl)
  simpa using this

theorem ofFn_padBE : ∀ (n x : Nat),
    List.ofFn (fun i : Fin n => x / 256 ^ (n - 1 - i.val) % 256) = padBE n x
  | 0, _ => rfl
  | n + 1, x => by
    rw [List.ofFn_succ_last, padBE, ← ofFn_padBE n (x / 256)]
    congr 1
    · congr 1; funext i
      simp only [Fin.coe_castSucc]
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ']
      congr 3; omega
    · simp

theorem octets_beN (n x : Nat) : octets (beN n x) = padBE n x := by
  rw [← ofFn_padBE]
  simp only [octets, beN, Array.toList_ofFn, List.map_ofFn]
  congr 1

theorem decodeBE_beN (n x : Nat) : decodeBE (beN n x) = x % 256 ^ n := by
  rw [decodeBE_octets, octets_beN, valB_padBE]

theorem beN_decodeBE (b : ByteArray) : beN b.size (decodeBE b) = b := by
  apply octets_inj
  rw [octets_beN, decodeBE_octets, ← octets_length, padBE_valB _ (octets_lt b)]

/-! ## Points -/

/-- The SEC1 / curve-equation conditions on an affine point, in plain arithmetic. -/
def OnCurve (c : EC.Curve) (x y : Nat) : Prop :=
  x < c.p ∧ y < c.p ∧ (y * y) % c.p = (x * x * x + c.a * x + c.b) % c.p

theorem onCurve_iff (c : EC.Curve) (x y : Nat) : c.onCurve x y = true ↔ OnCurve c x y := by
  simp only [EC.Curve.onCurve, EC.Curve.mul', EC.Curve.add', Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, OnCurve]
  have e : ((x * (x * x % c.p) % c.p + c.a * x % c.p) % c.p + c.b) % c.p =
      (x * x * x + c.a * x + c.b) % c.p := by
    rw [Nat.mod_add_mod (x * (x * x % c.p) % c.p + c.a * x % c.p) c.p c.b,
      Nat.add_right_comm (x * (x * x % c.p) % c.p) (c.a * x % c.p) c.b,
      Nat.add_mod_mod (x * (x * x % c.p) % c.p + c.b) (c.a * x) c.p,
      Nat.add_assoc, Nat.mod_add_mod (x * (x * x % c.p)) c.p (c.b + c.a * x),
      show (x * (x * x % c.p) + (c.b + c.a * x)) % c.p =
        (x * (x * x % c.p) % c.p + (c.b + c.a * x)) % c.p from (Nat.mod_add_mod _ _ _).symm,
      Nat.mul_mod_mod, Nat.mod_add_mod, ← Nat.mul_assoc]
    congr 1; omega
  rw [e]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩

theorem encodePoint_size (c : EC.Curve) (x y : Nat) : (c.encodePoint x y).size = 2 * c.len + 1 := by
  simp [EC.Curve.encodePoint, ByteArray.size_append]; omega

theorem octets_encodePoint (c : EC.Curve) (x y : Nat) :
    octets (c.encodePoint x y) = 4 :: (padBE c.len x ++ padBE c.len y) := by
  rw [EC.Curve.encodePoint, octets_append, octets_append, octets_beN, octets_beN]
  rfl

theorem byteAt_octets (b : ByteArray) (i : Nat) : (byteAt b i).toNat = (octets b).getD i 0 := by
  rw [byteAt_eq_getD]
  simp only [octets, List.getD_eq_getElem?_getD, List.getElem?_map, Array.getD_eq_getD_getElem?,
    Array.getElem?_toList]
  cases b.data[i]? <;> rfl

/-- **SEC1 point decoding is sound and complete** (for curves whose `p` fits in `len` octets,
    as P-256 and P-384 do). -/
theorem decodePoint_iff (c : EC.Curve) (hp : c.p ≤ 256 ^ c.len) (b : ByteArray) (q : EC.Curve.Jac) :
    c.decodePoint b = some q ↔ ∃ x y, q = (x, y, 1) ∧ OnCurve c x y ∧ b = c.encodePoint x y := by
  constructor
  · intro h
    obtain ⟨x, y, rfl, hon, hs, h0⟩ := c.decodePoint_sound b q h
    refine ⟨x, y, rfl, (onCurve_iff c x y).mp hon, ?_⟩
    unfold EC.Curve.decodePoint at h
    rw [if_neg (by simp [hs, h0])] at h
    simp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hx, hy, -⟩ := h
      apply octets_inj
      rw [octets_encodePoint, ← hx, ← hy, decodeBE_octets, decodeBE_octets, octets_extract,
        octets_extract]
      have hl := octets_length b
      rw [hs] at hl
      have hb0 := byteAt_octets b 0
      rw [h0] at hb0
      have hlt := octets_lt b
      cases hob : octets b with
      | nil => rw [hob] at hl; simp at hl
      | cons z rest =>
        rw [hob] at hl hb0 hlt
        simp only [List.getD_cons_zero] at hb0
        simp only [List.length_cons] at hl
        have hr : ∀ d ∈ rest, d < 256 := fun d hd => hlt d (by simp [hd])
        have e1 : 1 + 2 * c.len - (1 + c.len) = c.len := by omega
        have hz : z = 4 := by rw [← hb0]; rfl
        subst hz
        simp only [e1, show 1 + c.len - 1 = c.len by omega, show 1 + c.len = c.len + 1 by omega,
          List.drop_succ_cons, List.drop_zero]
        rw [show c.len + 1 - 1 = c.len by omega, show 1 + 2 * c.len - (c.len + 1) = c.len by omega]
        have ht : (rest.take c.len).length = c.len := by simp; omega
        have hd : (rest.drop c.len).length = c.len := by simp; omega
        have hd' : (rest.drop c.len).take c.len = rest.drop c.len := List.take_of_length_le (by omega)
        rw [hd']
        have p1 := padBE_valB (rest.take c.len) (fun d hd => hr d (List.mem_of_mem_take hd))
        have p2 := padBE_valB (rest.drop c.len) (fun d hd => hr d (List.mem_of_mem_drop hd))
        rw [ht] at p1; rw [hd] at p2
        rw [p1, p2, List.take_append_drop]
    · cases h
  · rintro ⟨x, y, rfl, hon, rfl⟩
    have hx : x < 256 ^ c.len := Nat.lt_of_lt_of_le hon.1 hp
    have hy : y < 256 ^ c.len := Nat.lt_of_lt_of_le hon.2.1 hp
    unfold EC.Curve.decodePoint
    have hs := encodePoint_size c x y
    have h0 : byteAt (c.encodePoint x y) 0 = 4 := by
      apply UInt8.toNat_inj.mp
      rw [byteAt_octets, octets_encodePoint]; rfl
    rw [if_neg (by simp [hs, h0])]
    simp only
    have ex : decodeBE ((c.encodePoint x y).extract 1 (1 + c.len)) = x := by
      rw [decodeBE_octets, octets_extract, octets_encodePoint]
      rw [show 1 + c.len - 1 = c.len by omega, List.drop_one, List.tail_cons,
        List.take_append_of_le_length (by simp [padBE_length]),
        List.take_of_length_le (by simp [padBE_length]), valB_padBE, Nat.mod_eq_of_lt hx]
    have ey : decodeBE ((c.encodePoint x y).extract (1 + c.len) (1 + 2 * c.len)) = y := by
      rw [decodeBE_octets, octets_extract, octets_encodePoint]
      have : 1 + 2 * c.len - (1 + c.len) = c.len := by omega
      rw [this, show 1 + c.len = (c.len + 1) by omega, List.drop_succ_cons,
        List.drop_append_of_le_length (by simp [padBE_length]),
        List.drop_eq_nil_of_le (by simp [padBE_length]),
        List.nil_append, List.take_of_length_le (by simp [padBE_length]), valB_padBE,
        Nat.mod_eq_of_lt hy]
    rw [ex, ey, if_pos ((onCurve_iff c x y).mpr hon)]

theorem fits256 : EC.P256.p ≤ 256 ^ EC.P256.len := by decide
theorem fits384 : EC.P384.p ≤ 256 ^ EC.P384.len := by decide

theorem beN_size (n x : Nat) : (beN n x).size = n := by
  rw [← octets_length, octets_beN, padBE_length]

/-- **P-256 ECDH** (`EC.p256Shared`, used by the client and the server for the secp256r1 key
    share): it returns a value only for a peer share that is a valid uncompressed point
    (RFC 8446 §4.2.8.2), and the shared secret is the x-coordinate as exactly 32 octets, leading
    zeros kept (§7.4.2). -/
theorem p256Shared_spec {d : Nat} {peer z : ByteArray} (h : EC.p256Shared d peer = some z) :
    z.size = 32 ∧ ∃ x y, OnCurve EC.P256 x y ∧ peer = EC.P256.encodePoint x y := by
  unfold EC.p256Shared at h
  cases hq : EC.P256.decodePoint peer with
  | none => simp [hq, bind, Option.bind] at h
  | some q =>
    obtain ⟨x, y, -, ho, he⟩ := (decodePoint_iff EC.P256 fits256 peer q).1 hq
    refine ⟨?_, x, y, ho, he⟩
    cases ha : EC.P256.toAffine (EC.P256.smulFixed d q) with
    | none => simp [hq, ha, bind, Option.bind] at h
    | some p =>
      obtain ⟨x', y'⟩ := p
      simp only [hq, ha, bind, Option.bind, pure, Option.some.injEq] at h
      rw [← h, beN_size]

end LeanTLS.Der
