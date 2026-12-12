import LeanTLS.Curve.Curves
/-!
# P-256 ECDH computes the x-coordinate of `[d]Q` (RFC 8446 §7.4.2, SEC 1 §3.3.1)

`p256Shared_eq`: for every private scalar `d < n` (the keys `EC.p256Keygen` makes are in
`[1, n-1]`) and every peer key share, `EC.p256Shared d peer` — the function the client and the
server call for secp256r1 — returns `z` exactly when the peer share is the uncompressed encoding
`04 ‖ X ‖ Y` of a point `Q` on the curve (coordinates below `p`), `[d]Q` (`CurveSpec.smul`, the
specification's scalar multiplication) is an affine point, and `z` is its x-coordinate as 32
octets. It returns nothing when `[d]Q = O`.

The statement is against `EC.p256Shared` and the specification `CurveSpec` only. The proof goes
through the current implementation (`smulFixed_eq_smul`, `smul_rep`, `toAffine_rep`).
-/
namespace LeanTLS.Spec.ECDH
open LeanTLS LeanTLS.Curve LeanTLS.CurveSpec LeanTLS.Der

theorem bits_P256 (d : Nat) (hd : d < EC.P256.n) : d < 2 ^ EC.P256.bits :=
  Nat.lt_trans hd Nat.lt_log2_self

/-- `p256Shared` on a decoded point, in terms of the specification. -/
theorem shared_point (d : Nat) (hd : d < EC.P256.n) (x y : Nat) (hx : x < EC.P256.p)
    (hy : y < EC.P256.p)
    (hon : OnCurve (Fin.ofNat EC.P256.p EC.P256.a) (Fin.ofNat EC.P256.p EC.P256.b)
      (.aff (Fin.ofNat _ x) (Fin.ofNat _ y))) :
    EC.P256.toAffine (EC.P256.smulFixed d (x, y, 1)) =
      affineOf (smul (Fin.ofNat EC.P256.p EC.P256.a) d (.aff (Fin.ofNat _ x) (Fin.ofNat _ y))) := by
  have hc := good_P256
  rw [EC.Curve.smulFixed_eq_smul _ _ _ (bits_P256 d hd)]
  exact toAffine_rep EC.P256 hc.fp hc.pos _ _
    (smul_rep EC.P256 hc.fp hc.pos _ _ (rep_affine EC.P256 hc x y hx hy) hon d)

theorem shared_eval (d : Nat) (peer : ByteArray) :
    EC.p256Shared d peer = (EC.P256.decodePoint peer).bind fun q =>
      (EC.P256.toAffine (EC.P256.smulFixed d q)).map fun xy => beN 32 xy.1 := by
  unfold EC.p256Shared
  rw [Option.bind_eq_bind]
  cases EC.P256.decodePoint peer with
  | none => rw [Option.bind_none, Option.bind_none]
  | some q =>
    rw [Option.bind_some, Option.bind_some]
    cases EC.P256.toAffine (EC.P256.smulFixed d q) with
    | none => rw [Option.bind_eq_bind, Option.bind_none, Option.map_none]
    | some xy =>
      obtain ⟨a, b⟩ := xy
      rw [Option.bind_eq_bind, Option.bind_some, Option.map_some]
      rfl

theorem p256Shared_iff (d : Nat) (hd : d < EC.P256.n) (peer z : ByteArray) :
    EC.p256Shared d peer = some z ↔
      ∃ x y : Nat, x < EC.P256.p ∧ y < EC.P256.p ∧
        OnCurve (Fin.ofNat EC.P256.p EC.P256.a) (Fin.ofNat EC.P256.p EC.P256.b)
          (.aff (Fin.ofNat _ x) (Fin.ofNat _ y)) ∧
        octets peer = 4 :: (padBE 32 x ++ padBE 32 y) ∧
        ∃ X Y : Fin EC.P256.p,
          smul (Fin.ofNat EC.P256.p EC.P256.a) d (.aff (Fin.ofNat _ x) (Fin.ofNat _ y)) = .aff X Y ∧
          octets z = padBE 32 X.val := by
  have hc := good_P256
  rw [shared_eval]
  constructor
  · intro h
    cases hq : EC.P256.decodePoint peer with
    | none => rw [hq, Option.bind_none] at h; exact absurd h.symm (Option.some_ne_none z)
    | some q =>
      rw [hq, Option.bind_some] at h
      obtain ⟨x, y, rfl, ho, he⟩ := (decodePoint_iff EC.P256 fits256 peer q).1 hq
      obtain ⟨hx, hy, hon⟩ := (onCurve_spec EC.P256 hc x y).1 ((onCurve_iff _ _ _).2 ho)
      refine ⟨x, y, hx, hy, hon, by rw [he, octets_encodePoint]; rfl, ?_⟩
      rw [shared_point d hd x y hx hy hon] at h
      revert h
      cases hs : smul (Fin.ofNat EC.P256.p EC.P256.a) d (.aff (Fin.ofNat _ x) (Fin.ofNat _ y)) with
      | inf =>
        intro h; rw [affineOf, Option.map_none] at h; exact absurd h.symm (Option.some_ne_none z)
      | aff X Y =>
        intro h
        refine ⟨X, Y, rfl, ?_⟩
        rw [affineOf, Option.map_some, Option.some.injEq] at h
        rw [← h, octets_beN]
  · rintro ⟨x, y, hx, hy, hon, hpeer, X, Y, hs, hz⟩
    have he : peer = EC.P256.encodePoint x y := by
      apply octets_inj; rw [hpeer, octets_encodePoint]; rfl
    have ho : Der.OnCurve EC.P256 x y :=
      (onCurve_iff _ _ _).1 ((onCurve_spec EC.P256 hc x y).2 ⟨hx, hy, hon⟩)
    have hq : EC.P256.decodePoint peer = some (x, y, 1) :=
      (decodePoint_iff EC.P256 fits256 peer _).2 ⟨x, y, rfl, ho, he⟩
    rw [hq, Option.bind_some, shared_point d hd x y hx hy hon, hs, affineOf, Option.map_some,
      Option.some.injEq]
    apply octets_inj
    rw [octets_beN, hz]

/-- **P-256 ECDH (RFC 8446 §7.4.2, SEC 1 §3.3.1): the shared secret is the x-coordinate of
`[d]Q`**, as exactly 32 octets, for every private key `d < n` and every peer share; a share that
is not the encoding of a point on the curve (SP 800-186 parameters `CurveSpec.P256`), or with
`[d]Q = O`, gives no secret. -/
theorem p256Shared_eq (d : Nat) (hd : d < CurveSpec.P256.n) (peer z : ByteArray) :
    EC.p256Shared d peer = some z ↔
      ∃ x y : Nat, x < CurveSpec.P256.p ∧ y < CurveSpec.P256.p ∧
        OnCurve CurveSpec.P256.fa CurveSpec.P256.fb (.aff (Fin.ofNat _ x) (Fin.ofNat _ y)) ∧
        octets peer = 4 :: (padBE 32 x ++ padBE 32 y) ∧
        ∃ X Y : Fin CurveSpec.P256.p,
          smul CurveSpec.P256.fa d (.aff (Fin.ofNat _ x) (Fin.ofNat _ y)) = .aff X Y ∧
          octets z = padBE 32 X.val := by
  rw [P256_fa, P256_fb]
  exact p256Shared_iff d hd peer z

end LeanTLS.Spec.ECDH
