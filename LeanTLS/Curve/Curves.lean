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


/-! ## P-384 -/

instance : NeZero EC.P384.p := ⟨by decide +kernel⟩
instance : NeZero CurveSpec.P384.p := ⟨by decide +kernel⟩

theorem good_P384 : Good EC.P384 where
  pos := by decide +kernel
  npos := by decide +kernel
  fp := Primes.p384_prime.1
  fn := Primes.n384_prime.1
  gx := by decide +kernel
  gy := by decide +kernel
  gOn := by decide +kernel
  fits := by decide +kernel

theorem P384_fa : CurveSpec.P384.fa = Fin.ofNat EC.P384.p EC.P384.a := Fin.ext (by decide +kernel)
theorem P384_fb : CurveSpec.P384.fb = Fin.ofNat EC.P384.p EC.P384.b := Fin.ext (by decide +kernel)
theorem P384_nlen : CurveSpec.P384.nlen = Nat.log2 EC.P384.n + 1 := by decide +kernel

theorem verifyC_P384 (Q : Point EC.P384.p) (H : List Nat) (r s : Nat) :
    VerifyC EC.P384 Q H r s ↔ Verify CurveSpec.P384 Q H r s := by
  simp only [VerifyC, Verify, P384_fa, P384_nlen]
  exact Iff.rfl

/-- **ECDSA P-384 verification (`EC.verifyDer EC.P384`) is SEC 1 §4.1.4 / FIPS 186-5 §6.4.2**
on SEC 1 / DER encodings: the public key is `04 ‖ X ‖ Y` (48 octets each) for a point on the
curve, the signature is DER `SEQUENCE { INTEGER r, INTEGER s }`, and `Verify` holds on the
digest. -/
theorem verifyDer_P384 (pub : ByteArray) (h : RSA.Hash) (msg sig : ByteArray) :
    EC.verifyDer EC.P384 pub h msg sig = true ↔
      ∃ x y r s : Nat, x < CurveSpec.P384.p ∧ y < CurveSpec.P384.p ∧
        PublicKeyOk CurveSpec.P384 (.aff (Fin.ofNat _ x) (Fin.ofNat _ y)) ∧
        octets pub = 4 :: (padBE 48 x ++ padBE 48 y) ∧
        (seqV [intV r, intV s]).WF ∧ octets sig = (seqV [intV r, intV s]).encode ∧
        Verify CurveSpec.P384 (.aff (Fin.ofNat _ x) (Fin.ofNat _ y)) (octets (h.digest msg)) r s := by
  rw [verifyDer_iff EC.P384 good_P384]
  simp only [PublicKeyOk, P384_fa, P384_fb, ne_eq, reduceCtorEq,
    not_false_eq_true, true_and]
  exact Iff.rfl


/-! ## P-521 -/

instance : NeZero EC.P521.p := ⟨by decide +kernel⟩
instance : NeZero CurveSpec.P521.p := ⟨by decide +kernel⟩

/-- The P-521 base point order: its primality certificate is not generated yet (`n - 1` has a
    301-bit composite cofactor that our ECM run has not split), so the P-521 theorems take
    Fermat's property of `n` (implied by, and the only use made of, its primality) as a
    hypothesis. -/
theorem good_P521 (hn : Fermat EC.P521.n) : Good EC.P521 where
  pos := by decide +kernel
  npos := by decide +kernel
  fp := Primes.p521_prime.1
  fn := hn
  gx := by decide +kernel
  gy := by decide +kernel
  gOn := by decide +kernel
  fits := by decide +kernel

theorem P521_fa : CurveSpec.P521.fa = Fin.ofNat EC.P521.p EC.P521.a := Fin.ext (by decide +kernel)
theorem P521_fb : CurveSpec.P521.fb = Fin.ofNat EC.P521.p EC.P521.b := Fin.ext (by decide +kernel)
theorem P521_nlen : CurveSpec.P521.nlen = Nat.log2 EC.P521.n + 1 := by decide +kernel

theorem verifyC_P521 (Q : Point EC.P521.p) (H : List Nat) (r s : Nat) :
    VerifyC EC.P521 Q H r s ↔ Verify CurveSpec.P521 Q H r s := by
  simp only [VerifyC, Verify, P521_fa, P521_nlen]
  exact Iff.rfl

set_option exponentiation.threshold 600 in
set_option maxRecDepth 20000 in
/-- **ECDSA P-521 verification (`EC.verifyDer EC.P521`) is SEC 1 §4.1.4 / FIPS 186-5 §6.4.2**
on SEC 1 / DER encodings: the public key is `04 ‖ X ‖ Y` (66 octets each) for a point on the
curve, the signature is DER `SEQUENCE { INTEGER r, INTEGER s }`, and `Verify` holds on the
digest. -/
theorem verifyDer_P521 (hn : Fermat EC.P521.n) (pub : ByteArray) (h : RSA.Hash) (msg sig : ByteArray) :
    EC.verifyDer EC.P521 pub h msg sig = true ↔
      ∃ x y r s : Nat, x < CurveSpec.P521.p ∧ y < CurveSpec.P521.p ∧
        PublicKeyOk CurveSpec.P521 (.aff (Fin.ofNat _ x) (Fin.ofNat _ y)) ∧
        octets pub = 4 :: (padBE 66 x ++ padBE 66 y) ∧
        (seqV [intV r, intV s]).WF ∧ octets sig = (seqV [intV r, intV s]).encode ∧
        Verify CurveSpec.P521 (.aff (Fin.ofNat _ x) (Fin.ofNat _ y)) (octets (h.digest msg)) r s := by
  rw [verifyDer_iff EC.P521 (good_P521 hn)]
  simp only [PublicKeyOk, P521_fa, P521_fb, ne_eq, reduceCtorEq,
    not_false_eq_true, true_and]
  exact Iff.rfl

end LeanTLS.Curve
