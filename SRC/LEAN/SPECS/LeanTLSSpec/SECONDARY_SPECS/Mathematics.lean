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
# Secondary specs: Requirements T81-T83 (`LeanTLSMath/Requirements.lean`, proved with Mathlib)

Each statement is the statement of the requirement theorem it names, copied word for word;
the theorem proves it. The primary specs in `SPECS_FOR_HUMANS` are conjunctions of these.
Kept identical to the requirement theorems: each proof in
`LeanTLSProofs/Secondary` is the theorem itself (`@T…`), so any drift fails the build.
-/

namespace LeanTLSMath.Requirements.Spec
open LeanTLS LeanTLS.Curve LeanTLS.CurveSpec LeanTLS.Der

/--SECONDARY SPEC
T81 — the P-521 group order is prime; `n·G = O` on all three curves (FIPS 186-5, SP 800-186 §3.2.1; SEC 1 §3.1.1.2.1 "n is prime").
Proved by `LeanTLSMath.Requirements.T81_orders`.
-/
def T81_orders : Prop :=
  Pratt.IsPrime EC.P521.n ∧ Good EC.P521 ∧
    smul (Fin.ofNat EC.P256.p EC.P256.a) EC.P256.n (Gpt EC.P256) = .inf ∧
    smul (Fin.ofNat EC.P384.p EC.P384.a) EC.P384.n (Gpt EC.P384) = .inf ∧
    smul (Fin.ofNat EC.P521.p EC.P521.a) EC.P521.n (Gpt EC.P521) = .inf

set_option maxRecDepth 20000 in
/--SECONDARY SPEC
T82 — ECDSA signing is correct (FIPS 186-5 §6.4.1, SEC 1 §4.1.3).
Proved by `LeanTLSMath.Requirements.T82_ecdsa_sign`.
-/
def T82_ecdsa_sign : Prop :=
  ∀ (d : Nat) (digest : ByteArray) (r s : Nat),
    (Sign.ecdsaSign EC.P256 d digest = some (r, s) →
      Verify CurveSpec.P256 (smul CurveSpec.P256.fa d CurveSpec.P256.G) (octets digest) r s) ∧
    (Sign.ecdsaSign EC.P384 d digest = some (r, s) →
      Verify CurveSpec.P384 (smul CurveSpec.P384.fa d CurveSpec.P384.G) (octets digest) r s) ∧
    (Sign.ecdsaSign EC.P521 d digest = some (r, s) →
      Verify CurveSpec.P521 (smul CurveSpec.P521.fa d CurveSpec.P521.G) (octets digest) r s)

/--SECONDARY SPEC
T82 over the digit code.
Proved by `LeanTLSMath.Requirements.T82_digits`.
-/
def T82_digits : Prop :=
  ∀ (sk digest : ByteArray) (hs : sk.size = 32) (hd : decodeBE sk < EC.P256.n)
    (r s : Nat) (h : Sign.ecdsaSignKey sk digest = some (r, s)),
    Verify CurveSpec.P256 (smul CurveSpec.P256.fa (decodeBE sk) CurveSpec.P256.G) (octets digest) r s

/--SECONDARY SPEC
T83 — RSASSA-PSS signing is correct (RFC 8017 §8.1.1, §9.1.1, §5.2.1).
Proved by `LeanTLSMath.Requirements.T83_pss_sign`.
-/
def T83_pss_sign : Prop :=
  ∀ (n e d p q : Nat) (hp : Pratt.IsPrime p) (hq : Pratt.IsPrime q) (hpq : p ≠ q)
    (hn : n = p * q) (hed : e * d % Nat.lcm (p - 1) (q - 1) = 1) (h : RSA.Hash)
    (msg salt sig : ByteArray) (hs : Sign.pssSign n d h msg salt = some sig),
    Spec.PKCS1.PssValid n e (Spec.RSAProps.hashAlg h) salt.size msg.data.toList sig.data.toList ∧
    RSA.verifyPssSalt ⟨n, e⟩ h salt.size msg sig = true

end LeanTLSMath.Requirements.Spec
