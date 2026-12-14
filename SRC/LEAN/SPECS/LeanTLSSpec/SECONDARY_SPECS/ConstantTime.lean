import LeanTLS
import LeanTLS.Spec.Defs.Model
import LeanTLS.Spec.Defs.X509
import LeanTLS.Spec.Defs.Curve
import LeanTLS.Spec.Defs.Prims
import LeanTLS.Spec.SHA2Spec
import LeanTLS.Spec.ChaChaSpec
import LeanTLS.Spec.HmacSpec
import LeanTLS.Spec.X25519Spec
import LeanTLS.Spec.PemSpec
import LeanTLS.Spec.RSASpec
import LeanTLS.Curve.Spec
/-!
# Secondary specs: Side-channel requirements T86-T92 (`LeanTLS/Requirements/CT.lean`)

Each statement is the statement of the requirement theorem it names, copied word for word;
the theorem proves it. The primary specs in `SPECS_FOR_HUMANS` are conjunctions of these.
Kept identical to the requirement theorems: each proof in
`LeanTLSProofs/Secondary` is the theorem itself (`@T…`), so any drift fails the build.
-/

namespace LeanTLS.Requirements.Spec
open LeanTLS CT

/--SECONDARY SPEC
T86 — fixed-width prime-field arithmetic.
Proved by `LeanTLS.Requirements.T86_field`.
-/
def T86_field : Prop :=
  F25519.Ok ∧ FP256.Ok ∧ Sign.FN256.Ok ∧
    F25519.p = 2 ^ 255 - 19 ∧ FP256.p = EC.P256.p ∧ Sign.FN256.p = EC.P256.n ∧
    ∀ (F : Field), F.Ok → ∀ (A C : List UInt32), F.WF A → F.WF C →
      (F.φ (Id.run (fmul F A C)) = F.φ A * F.φ C % F.p ∧
       F.φ (Id.run (fadd F A C)) = (F.φ A + F.φ C) % F.p ∧
       F.φ (Id.run (fsub F A C)) = (F.φ A + F.p - F.φ C % F.p) % F.p ∧
       F.φ (Id.run (ofPlain F A)) = val A ∧
       val (Id.run (toPlain F A)) = F.φ A ∧
       ∀ e, F.φ (Id.run (fpow F A e)) = F.φ A ^ e % F.p)

/--SECONDARY SPEC
T87 — no branch on point equality or infinity, and the SEC 1 group law.
Proved by `LeanTLS.Requirements.T87_complete`.
-/
def T87_complete : Prop :=
  ∀ (F : Field) (hF : F.Ok) (c : EC.Curve) (hp : c.p = F.p)
    (P Q : JP UInt32) (p q : EC.Curve.Jac) (hP : PRel F P p) (hQ : PRel F Q q)
    (kd : List UInt32),
    PRel F (Id.run (dblP F c.a P)) (c.double p) ∧
    PRel F (Id.run (addP F c.a P Q)) (c.add p q) ∧
    PRel F (Id.run (smulP F c.a c.bits kd P)) (c.smulFixed (val kd) p) ∧
    (dblP F c.a P : Leak.Rec _).evs = dblEvs F c.a ∧
    (addP F c.a P Q : Leak.Rec _).evs = addEvs F c.a ∧
    (smulP F c.a c.bits kd P : Leak.Rec _).evs =
      (List.replicate c.bits (.op "bit" :: stepEvs F c.a)).flatten

/--SECONDARY SPEC
T88 — X25519 on digits.
Proved by `LeanTLS.Requirements.T88_x25519`.
-/
def T88_x25519 : Prop :=
  ∀ (k u k' u' : ByteArray),
    X25519.x25519 k u = X25519.x25519Nat k u ∧
    X25519.x25519 k u =
      wordsBytes (x25519M (m := Leak.Rec) (bytesW k 32) (digitsOf 8 (X25519.decodeU u))).val ∧
    Leak.trace (x25519M (m := Leak.Rec) (bytesW k 32) (digitsOf 8 (X25519.decodeU u))) =
      Leak.trace (x25519M (m := Leak.Rec) (bytesW k' 32) (digitsOf 8 (X25519.decodeU u')))

/--SECONDARY SPEC
T89 — P-256 key shares, ECDH and key-pair checks on digits.
Proved by `LeanTLS.Requirements.T89_p256`.
-/
def T89_p256 : Prop :=
  ∀ (group : Nat) (priv : ByteArray) (h : group ≠ TLS13.GROUP_X25519) (d : Nat)
    (bs : List UInt32) (hb : bs.length = 32) (kd : List UInt32) (x y : Nat) (hx : x < EC.P256.p)
    (hy : y < EC.P256.p),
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
      keyScalarEvs ++ (p256MulEvs ++ List.replicate 32 (.op "byte"))

/--SECONDARY SPEC
T90 — ECDSA P-256 signing on digits.
Proved by `LeanTLS.Requirements.T90_ecdsa`.
-/
def T90_ecdsa : Prop :=
  ∀ (c : EC.Curve) (d : Nat) (digest : ByteArray) (cd kd xd : List UInt32)
    (hc : cd.length = 8) (hk : kd.length = 8) (hx : xd.length = 8) (e d' : Nat),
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
    (Sign.sigM kd xd e d' : Leak.Rec _).evs = Sign.sigEvs

/--SECONDARY SPEC
T91 — every operation on a secret emits an event, and the binaries compute what the recorded run computes.
Proved by `LeanTLS.Requirements.T91_ticks`.
-/
def T91_ticks : Prop :=
  ∀ (a b c d : UInt32) (i : Nat) (k u : ByteArray) (kd : List UInt32) (x y : Nat)
    (hx : x < EC.P256.p) (hy : y < EC.P256.p),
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
      Id.run (p256MulD kd x y) = (p256MulD (m := Leak.Rec) kd x y).val)

/--SECONDARY SPEC
T92 — fixed scalar length; time no longer follows leading zeros.
Proved by `LeanTLS.Requirements.T92_fixed_length`.
-/
def T92_fixed_length : Prop :=
  ∀ (x y : Nat) (k k' u u' : ByteArray),
    (p256MulD (digitsOf 8 1) x y : Leak.Rec _).evs =
      (p256MulD (digitsOf 8 (EC.P256.n - 1)) x y : Leak.Rec _).evs ∧
    p256MulEvs = montMulEvs FP256.n 8 ++ montMulEvs FP256.n 8 ++
      ((List.replicate 256 (.op "bit" :: stepEvs FP256 EC.P256.a)).flatten ++ affEvs FP256) ∧
    Leak.trace (x25519M (m := Leak.Rec) (bytesW k 32) (digitsOf 8 (X25519.decodeU u))) =
      Leak.trace (x25519M (m := Leak.Rec) (bytesW k' 32) (digitsOf 8 (X25519.decodeU u')))

end LeanTLS.Requirements.Spec
