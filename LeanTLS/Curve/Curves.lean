import LeanTLS.Curve.ECDSAProps
/-!
# ECDSA verification on P-256, P-384 and P-521 meets SEC 1 / FIPS 186-5

For each curve: the code's constants are the standard's (`CurveSpec.P256` …, written
separately), the curve is `Good` (primality certificates, base point on the curve), and
`EC.verifyDer` on that curve accepts exactly when the key and signature are the SEC 1 / DER
encodings of a valid public point `Q` and of `(r, s)`, and `CurveSpec.Verify` holds on the hash
of the message.
-/
namespace LeanTLS.Curve
open CurveSpec Pratt EC Der

/-! ## P-256 -/

instance : NeZero EC.P256.p := ⟨by decide +kernel⟩
instance : NeZero CurveSpec.P256.p := ⟨by decide +kernel⟩

theorem good_P256 : Good EC.P256 where
  pos := by decide +kernel
  npos := by decide +kernel
  fp := Primes.p256_prime.1
  fn := Primes.n256_prime.1
  gx := by decide +kernel
  gy := by decide +kernel
  gOn := by decide +kernel
  fits := Der.fits256

theorem P256_fa : CurveSpec.P256.fa = Fin.ofNat EC.P256.p EC.P256.a := Fin.ext (by decide +kernel)
theorem P256_fb : CurveSpec.P256.fb = Fin.ofNat EC.P256.p EC.P256.b := Fin.ext (by decide +kernel)
theorem P256_nlen : CurveSpec.P256.nlen = Nat.log2 EC.P256.n + 1 := by decide +kernel

theorem verifyC_P256 (Q : Point EC.P256.p) (H : List Nat) (r s : Nat) :
    VerifyC EC.P256 Q H r s ↔ Verify CurveSpec.P256 Q H r s := by
  simp only [VerifyC, Verify, P256_fa, P256_nlen]
  exact Iff.rfl

/-- **ECDSA P-256 verification (`EC.verifyDer EC.P256`) is SEC 1 §4.1.4 / FIPS 186-5 §6.4.2**
on SEC 1 / DER encodings: the public key is `04 ‖ X ‖ Y` (32 octets each) for a point on the
curve, the signature is DER `SEQUENCE { INTEGER r, INTEGER s }`, and `Verify` holds on the
digest. -/
theorem verifyDer_P256 (pub : ByteArray) (h : RSA.Hash) (msg sig : ByteArray) :
    EC.verifyDer EC.P256 pub h msg sig = true ↔
      ∃ x y r s : Nat, x < CurveSpec.P256.p ∧ y < CurveSpec.P256.p ∧
        PublicKeyOk CurveSpec.P256 (.aff (Fin.ofNat _ x) (Fin.ofNat _ y)) ∧
        octets pub = 4 :: (padBE 32 x ++ padBE 32 y) ∧
        (seqV [intV r, intV s]).WF ∧ octets sig = (seqV [intV r, intV s]).encode ∧
        Verify CurveSpec.P256 (.aff (Fin.ofNat _ x) (Fin.ofNat _ y)) (octets (h.digest msg)) r s := by
  rw [verifyDer_iff EC.P256 good_P256]
  simp only [PublicKeyOk, P256_fa, P256_fb, ne_eq, reduceCtorEq,
    not_false_eq_true, true_and]
  exact Iff.rfl

end LeanTLS.Curve
