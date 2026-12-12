import LeanTLS.Requirements
import LeanTLS.Client
import LeanTLS.Curve.Props
/-!
# Side-channel requirements T86–T92: secrets on fixed-width digits

Not RFC 8446 sentences. They close the side-channel gaps the README listed after T59–T61:
GMP-backed `Nat` arithmetic on secrets, the exceptional-case branches of the elliptic-curve
formulas, nothing tying the events to every operation, and a scalar multiplication whose time
followed the scalar's leading zeros.

**The design (`LeanTLS/CT/Machine.lean`).** The secret-handling code is written over a monad `m`
and an abstract word type `W`. `Word W` offers only literals; every operation on a word is a
`Machine m W` operation (multiply-accumulate, add/subtract with carry, xor, or, masked select,
non-zero mask, bit mask, byte, pack). Because `W` is abstract, the code cannot branch on a word,
index memory with it, or turn it into a `Nat`: the only way to look at a secret is a `Machine`
operation. The only instance is `tickMachine` on `UInt32`, in which every operation first reports
one event (`Leak.tick`) and then computes a fixed-width `UInt32` result. So **every operation on a
secret emits an event by construction** (T91), and a constant event list (T88–T90, T92) means a
constant sequence of fixed-width operations. The binaries run the code in `Id`; the theorems run
it in `Leak.Rec`, which records the events. Value theorems are proved once for every monad with a
lawful `Run`, so they hold for both.

What the model does not see: the time of a single `UInt32` operation (the C compiler and the CPU),
cache and memory layout, and the `List` structure that carries the digits (its shape depends only
on lengths). Public data (`Nat` constants, lengths, peer points, signatures being verified) stays
on `Nat`. All proofs are kernel-checked; no `native_decide`, no `sorry`, no new axioms.
-/

namespace LeanTLS.Requirements
open LeanTLS CT

/-- **T86 — fixed-width prime-field arithmetic.** Montgomery multiplication, addition,
subtraction, entry/exit and public-exponent powers on `n` 32-bit digits compute the field
operations mod `p` for every well-formed input (`F.WF`: `n` digits, value `< p`; `F.φ`: the field
element a digit list stands for). The fields the binaries use are valid instances: GF(2²⁵⁵−19)
(X25519), GF(p) of P-256 (ECDH, key generation, `k·G`) and the integers mod the P-256 group order
`n` (ECDSA's `k⁻¹` and `s`). P-384 is used only to verify signatures (public data) and stays on
`Nat`. -/
theorem T86_field :
    F25519.Ok ∧ FP256.Ok ∧ Sign.FN256.Ok ∧
    F25519.p = 2 ^ 255 - 19 ∧ FP256.p = EC.P256.p ∧ Sign.FN256.p = EC.P256.n ∧
    ∀ (F : Field), F.Ok → ∀ (A C : List UInt32), F.WF A → F.WF C →
      (F.φ (Id.run (fmul F A C)) = F.φ A * F.φ C % F.p ∧
       F.φ (Id.run (fadd F A C)) = (F.φ A + F.φ C) % F.p ∧
       F.φ (Id.run (fsub F A C)) = (F.φ A + F.p - F.φ C % F.p) % F.p ∧
       F.φ (Id.run (ofPlain F A)) = val A ∧
       val (Id.run (toPlain F A)) = F.φ A ∧
       ∀ e, F.φ (Id.run (fpow F A e)) = F.φ A ^ e % F.p) := by
  refine ⟨F25519_ok, FP256_ok, Sign.FN256_ok, rfl, FP256_p, rfl, ?_⟩
  intro F hF A C hA hC
  exact ⟨(fmul_spec (m := Id) F hF A C hA hC).2, (fadd_spec (m := Id) F hF A C hA hC).2,
    (fsub_spec (m := Id) F hF A C hA hC).2, (ofPlain_spec (m := Id) F hF A hA).2,
    (toPlain_spec (m := Id) F hF A hA).2, fun e => (fpow_spec (m := Id) F hF A hA e).2⟩

/-- **T87 — no branch on point equality or infinity, and the SEC 1 group law.** Point doubling
and addition on digits (`CT.dblP`, `CT.addP`) compute every case (∞ operands, `P = Q`,
`P = −Q`) and select the result with masks (`CT.selP`), so their events are the same for all
points (`dblP_evs`, `addP_evs`). They return exactly `EC.Curve.double` and `EC.Curve.add`
(`PRel`: the digits stand for the Jacobian point), and those represent the SEC 1 affine group law
`CurveSpec.add` on points of the curve (`Curve.double_rep`, `Curve.add_rep`, existing). The
fixed-length multiple `CT.smulP` (`nb` steps whatever the scalar) is `EC.Curve.smulFixed`. -/
theorem T87_complete (F : Field) (hF : F.Ok) (c : EC.Curve) (hp : c.p = F.p)
    (P Q : JP UInt32) (p q : EC.Curve.Jac) (hP : PRel F P p) (hQ : PRel F Q q)
    (kd : List UInt32) :
    PRel F (Id.run (dblP F c.a P)) (c.double p) ∧
    PRel F (Id.run (addP F c.a P Q)) (c.add p q) ∧
    PRel F (Id.run (smulP F c.a c.bits kd P)) (c.smulFixed (val kd) p) ∧
    (dblP F c.a P : Leak.Rec _).evs = dblEvs F c.a ∧
    (addP F c.a P Q : Leak.Rec _).evs = addEvs F c.a ∧
    (smulP F c.a c.bits kd P : Leak.Rec _).evs =
      (List.replicate c.bits (.op "bit" :: stepEvs F c.a)).flatten :=
  ⟨dblP_sim (m := Id) F hF c hp P p hP, addP_sim (m := Id) F hF c hp P Q p q hP hQ,
    smulP_sim (m := Id) F c hF hp kd P p hP, dblP_evs F c.a P ⟨hP.wx.1, hP.wy.1, hP.wz.1⟩,
    addP_evs F c.a P Q ⟨hP.wx.1, hP.wy.1, hP.wz.1⟩ ⟨hQ.wx.1, hQ.wy.1, hQ.wz.1⟩,
    smulP_evs F c.a c.bits kd P ⟨hP.wx.1, hP.wy.1, hP.wz.1⟩⟩

/-- **T88 — X25519 on digits.** `X25519.x25519` (key shares and shared secrets of both binaries)
runs the masked Montgomery ladder on 8-digit field elements: 255 steps for every scalar, swaps
by masks, the clamped scalar bits read with `Machine.bit` from the key bytes. It returns exactly
the RFC 7748 ladder on `Nat` (`x25519Nat`, which T60 and the RFC vectors cover), and its events
are the same for every key and every u-coordinate. -/
theorem T88_x25519 (k u k' u' : ByteArray) :
    X25519.x25519 k u = X25519.x25519Nat k u ∧
    X25519.x25519 k u =
      wordsBytes (x25519M (m := Leak.Rec) (bytesW k 32) (digitsOf 8 (X25519.decodeU u))).val ∧
    Leak.trace (x25519M (m := Leak.Rec) (bytesW k 32) (digitsOf 8 (X25519.decodeU u))) =
      Leak.trace (x25519M (m := Leak.Rec) (bytesW k' 32) (digitsOf 8 (X25519.decodeU u'))) :=
  ⟨X25519.x25519_eq_nat k u, X25519.x25519_run_eq k u, x25519M_trace_eq k k' u u'⟩

/-- **T89 — P-256 key shares, ECDH and key-pair checks on digits.** The P-256 key share both
binaries send and the shared secret they compute (`keyShare`, also called by the server)
derive the scalar from the random bytes with masked digit operations (`CT.keyScalar`: reduce mod
`n − 1`, add 1) and multiply with `CT.p256MulD` (256 masked steps, `CT.smulP`); the private
key's public point (`Sign.ecPub`, load-time key check) does the same from the key's digits. They
return exactly the `Nat` reference functions (`EC.p256Keygen`, `EC.p256Shared`, `smulFixed`), and
the events of the scalar derivation and of the multiplication are the same for every scalar and
point. -/
theorem T89_p256 (group : Nat) (priv : ByteArray) (h : group ≠ TLS13.GROUP_X25519) (d : Nat)
    (bs : List UInt32) (hb : bs.length = 32) (kd : List UInt32) (x y : Nat) (hx : x < EC.P256.p)
    (hy : y < EC.P256.p) :
    keyShare group priv = (EC.p256PublicCT priv, EC.p256SharedCT priv) ∧
    keyShare group priv = ((EC.p256Keygen priv).2, EC.p256Shared (EC.p256Keygen priv).1) ∧
    (priv.size = 32 → EC.p256PublicCT priv = (let r := Id.run (p256PubM (bytesW priv 32))
      if r.1 = 0 then u8 4 ++ wordsBytes r.2.1 ++ wordsBytes r.2.2 else ByteArray.empty)) ∧
    Sign.ecPub d = EC.p256PubOfScalar d ∧
    Sign.ecPub d =
      (EC.P256.toAffine (EC.P256.smulFixed d EC.P256.G)).map (fun (x, y) => EC.P256.encodePoint x y) ∧
    (keyScalar bs : Leak.Rec _).evs = keyScalarEvs ∧
    (p256MulD kd x y : Leak.Rec _).evs = p256MulEvs ∧
    (p256PubM bs : Leak.Rec _).evs = keyScalarEvs ++ (p256MulEvs ++
      (List.replicate 32 (.op "byte") ++ List.replicate 32 (.op "byte"))) ∧
    (p256SharedM bs x y : Leak.Rec _).evs =
      keyScalarEvs ++ (p256MulEvs ++ List.replicate 32 (.op "byte")) :=
  ⟨keyShare_def group priv h, keyShare_p256 group priv h, p256PublicCT_def priv,
    rfl, Sign.ecPub_eq d, keyScalar_evs bs hb, p256MulD_evs kd x y, p256PubM_evs bs hb,
    p256SharedM_evs bs hb x y hx hy⟩

/-- **T90 — ECDSA P-256 signing on digits.** `Sign.ecdsaSign` on P-256 (the server's
CertificateVerify with an EC key) runs `Sign.ecdsaSignP256`: each RFC 6979 candidate becomes
digits (`Machine.pack`), `1 ≤ k < n` is a mask (`candOk`), `k·G` is `CT.p256MulD`, and
`r = x mod n`, `k⁻¹ = k^(n−2)` and `s = k⁻¹(e + r·d)` are digit operations mod `n` (`sigM`).
The signature is exactly `ecdsaSignRef`'s for every curve, key and digest; the events of the
candidate test and of `sigM` are the same for every nonce, coordinate, key and digest. The
nonce loop's accept/reject branch reads the mask: it shows only whether a candidate was
rejected (probability below 2⁻³² per candidate), not the accepted nonce. -/
theorem T90_ecdsa (c : EC.Curve) (d : Nat) (digest : ByteArray) (cd kd xd : List UInt32)
    (hc : cd.length = 8) (hk : kd.length = 8) (hx : xd.length = 8) (e d' : Nat) :
    Sign.ecdsaSign c d digest = Sign.ecdsaSignRef c d digest ∧
    Sign.ecdsaSign EC.P256 d digest = Sign.ecdsaSignP256 d digest ∧
    Sign.ecdsaSignP256 d digest = (Sign.rfc6979CT d digest).bind (Sign.p256Tail d digest) ∧
    Sign.p256Tail d digest kd =
      (if (Id.run (p256MulD kd EC.P256.gx EC.P256.gy)).1 = 0 then
        (if val (Id.run (Sign.sigM kd (Id.run (p256MulD kd EC.P256.gx EC.P256.gy)).2.1
              (Sign.bits2int EC.P256 digest % EC.P256.n) (d % EC.P256.n))).1 == 0 ||
            val (Id.run (Sign.sigM kd (Id.run (p256MulD kd EC.P256.gx EC.P256.gy)).2.1
              (Sign.bits2int EC.P256 digest % EC.P256.n) (d % EC.P256.n))).2 == 0 then none
         else some (val (Id.run (Sign.sigM kd (Id.run (p256MulD kd EC.P256.gx EC.P256.gy)).2.1
              (Sign.bits2int EC.P256 digest % EC.P256.n) (d % EC.P256.n))).1,
            val (Id.run (Sign.sigM kd (Id.run (p256MulD kd EC.P256.gx EC.P256.gy)).2.1
              (Sign.bits2int EC.P256 digest % EC.P256.n) (d % EC.P256.n))).2))
      else none) ∧
    (Sign.rfc6979CT d digest).map val = Sign.rfc6979 EC.P256 d digest ∧
    (Sign.candOk cd : Leak.Rec _).evs =
      isZeroEvs 8 ++ (List.replicate 8 (.op "sbb") ++ [.op "sbb", .op "sel"]) ∧
    (Sign.sigM kd xd e d' : Leak.Rec _).evs = Sign.sigEvs :=
  ⟨Sign.ecdsaSign_eq_ref c d digest, Sign.ecdsaSign_P256 d digest, rfl, Sign.p256Tail_def d digest kd,
    (Sign.rfc6979CT_eq d digest).1, Sign.candOk_evs cd hc, Sign.sigM_evs kd xd e d' hk hx⟩

/-- **T91 — every operation on a secret emits an event, and the binaries compute what the
recorded run computes.** The machine both runs use is `tickMachine` (`machine_id`,
`machine_rec`, by `rfl`), and each of its operations records exactly one event; since the
secret-handling code is generic in the word type, it has no other way to touch a secret word
(see the module comment). X25519's result in the binary (`Id`) is the result of the recorded run
(`Leak.Rec`), and so is the P-256 multiplication's (mask and coordinates). -/
theorem T91_ticks (a b c d : UInt32) (i : Nat) (k u : ByteArray) (kd : List UInt32) (x y : Nat)
    (hx : x < EC.P256.p) (hy : y < EC.P256.p) :
    (inferInstance : Machine Id UInt32) = tickMachine ∧
    (inferInstance : Machine Leak.Rec UInt32) = tickMachine ∧
    (Machine.mac a b c d : Leak.Rec _).evs = [.op "mac"] ∧
    (Machine.adc a b c : Leak.Rec _).evs = [.op "adc"] ∧
    (Machine.sbb a b c : Leak.Rec _).evs = [.op "sbb"] ∧
    (Machine.xor a b : Leak.Rec _).evs = [.op "xor"] ∧
    (Machine.or a b : Leak.Rec _).evs = [.op "or"] ∧
    (Machine.sel a b c : Leak.Rec _).evs = [.op "sel"] ∧
    (Machine.nz a : Leak.Rec _).evs = [.op "nz"] ∧
    (Machine.bit a i : Leak.Rec _).evs = [.op "bit"] ∧
    (Machine.byte a i : Leak.Rec _).evs = [.op "byte"] ∧
    (Machine.pack a b c d : Leak.Rec _).evs = [.op "pack"] ∧
    X25519.x25519 k u =
      wordsBytes (x25519M (m := Leak.Rec) (bytesW k 32) (digitsOf 8 (X25519.decodeU u))).val ∧
    (Id.run (p256MulD kd x y)).1 = (p256MulD (m := Leak.Rec) kd x y).val.1 ∧
    ((Id.run (p256MulD kd x y)).1 = 0 →
      Id.run (p256MulD kd x y) = (p256MulD (m := Leak.Rec) kd x y).val) :=
  ⟨machine_id, machine_rec, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    X25519.x25519_run_eq k u, (p256MulD_run_eq kd x y hx hy).1, (p256MulD_run_eq kd x y hx hy).2⟩

/-- **T92 — fixed scalar length; time no longer follows leading zeros.** Every scalar
multiplication on a secret runs a fixed number of steps (X25519: 255; P-256: 256, whatever the
digits), so the scalars `1` and `n − 1` (255 leading zero bits against none) give the same
events, for key generation, ECDH and the ECDSA nonce alike. The nonce is not blinded with a
multiple of the group order: that is not needed for a fixed-length multiplication, and keeping
`ecdsaSign_eq_ref` would need the group law (`n·G = ∞`, associativity), which is not proved
here. -/
theorem T92_fixed_length (x y : Nat) (k k' u u' : ByteArray) :
    (p256MulD (digitsOf 8 1) x y : Leak.Rec _).evs =
      (p256MulD (digitsOf 8 (EC.P256.n - 1)) x y : Leak.Rec _).evs ∧
    p256MulEvs = montMulEvs FP256.n 8 ++ montMulEvs FP256.n 8 ++
      ((List.replicate 256 (.op "bit" :: stepEvs FP256 EC.P256.a)).flatten ++ affEvs FP256) ∧
    Leak.trace (x25519M (m := Leak.Rec) (bytesW k 32) (digitsOf 8 (X25519.decodeU u))) =
      Leak.trace (x25519M (m := Leak.Rec) (bytesW k' 32) (digitsOf 8 (X25519.decodeU u'))) :=
  ⟨by rw [p256MulD_evs, p256MulD_evs], p256MulEvs_eq, x25519M_trace_eq k k' u u'⟩

end LeanTLS.Requirements
