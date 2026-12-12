import LeanTLSMath.ECDSASign
import LeanTLSMath.PssSign
import LeanTLS.Requirements
/-!
# Requirements T80–T83 (proof-only, with Mathlib)

These use Mathlib's elliptic-curve group and finite fields; no executable imports this library.
The functions they are about are the ones the binaries call (`CurveSpec.add`/`smul` are the
specification the code is proved against; `Sign.ecdsaSign`, `Sign.pssSign` are the server's
signers; `EC.P521` is the curve the client verifies with).
-/
namespace LeanTLSMath.Requirements
open LeanTLS LeanTLS.Curve LeanTLS.CurveSpec LeanTLS.Der LeanTLSMath LeanTLSMath.ECDSA

/-- **T80 — the elliptic-curve group law (SEC 1 §2.2.1).** "The set of points on E … forms an
abelian group." The specification's point addition `CurveSpec.add` (the affine formulas the
code is proved to compute) is Mathlib's Weierstrass point addition (`ψ_add`), so it is
associative on every curve with Δ ≠ 0 over a prime field of characteristic > 2, and scalar
multiplication by the binary expansion (`smul`) is `k • P`: `(m+n)·P = m·P + n·P`,
`(m·n)·P = m·(n·P)`. Before this, associativity was a hypothesis of `Curve.smul_eq_smulRep`. -/
theorem T80_group_law {p : ℕ} [NeZero p] [Fact p.Prime] (a b : Fin p) (hΔ : (W a b).Δ ≠ 0)
    (h2 : 2 < p) {P Q R : Point p} (hP : OnCurve a b P) (hQ : OnCurve a b Q) (hR : OnCurve a b R)
    (m n : ℕ) :
    add a (add a P Q) R = add a P (add a Q R) ∧
    smul a (m + n) P = add a (smul a m P) (smul a n P) ∧
    smul a (m * n) P = smul a m (smul a n P) ∧ smul a m P = smulRep a m P :=
  ⟨add_assoc' hΔ h2 hP hQ hR, smul_add' hΔ h2 hP m n, smul_mul' hΔ h2 hP m n,
    smul_eq_smulRep' hΔ h2 hP m⟩

/-- **T81 — the P-521 group order is prime; `n·G = O` on all three curves (FIPS 186-5,
SP 800-186 §3.2.1; SEC 1 §3.1.1.2.1 "n is prime").** The order `n` of P-521 is proved prime by
a kernel-checked elliptic-curve primality certificate (24 ECPP steps, `ECPP.prime_of_stepOk`,
then a Pratt certificate for the last 51-bit prime): no `n − 1` factorisation is needed. `Good
EC.P521` and P-521 verification (`verifyDer_P521'`) then hold with no hypothesis. `n·G = O` is
proved for each base point by a kernel run of the Jacobian checker (`order_P256/384/521`). -/
theorem T81_orders :
    EC.P521.n.Prime ∧ Good EC.P521 ∧
    smul (Fin.ofNat EC.P256.p EC.P256.a) EC.P256.n (Gpt EC.P256) = .inf ∧
    smul (Fin.ofNat EC.P384.p EC.P384.a) EC.P384.n (Gpt EC.P384) = .inf ∧
    smul (Fin.ofNat EC.P521.p EC.P521.a) EC.P521.n (Gpt EC.P521) = .inf :=
  ⟨P521.n521_prime, P521.good_P521', order_P256, order_P384, order_P521⟩

set_option maxRecDepth 20000 in
/-- **T82 — ECDSA signing is correct (FIPS 186-5 §6.4.1, SEC 1 §4.1.3).** Signature
generation: "R = k·G … r = x_R mod n … s = k⁻¹(e + r·d) mod n"; verification (§6.4.2, SEC 1
§4.1.4) must accept it. Every signature the server's signer `Sign.ecdsaSign` returns on P-256,
P-384 and P-521 verifies under `CurveSpec.Verify` (the specification `EC.verifyDer` is proved
equal to, T64) for the public key `d·G`. -/
theorem T82_ecdsa_sign (d : ℕ) (digest : ByteArray) (r s : ℕ) :
    (Sign.ecdsaSign EC.P256 d digest = some (r, s) →
      Verify CurveSpec.P256 (smul CurveSpec.P256.fa d CurveSpec.P256.G) (octets digest) r s) ∧
    (Sign.ecdsaSign EC.P384 d digest = some (r, s) →
      Verify CurveSpec.P384 (smul CurveSpec.P384.fa d CurveSpec.P384.G) (octets digest) r s) ∧
    (Sign.ecdsaSign EC.P521 d digest = some (r, s) →
      Verify CurveSpec.P521 (smul CurveSpec.P521.fa d CurveSpec.P521.G) (octets digest) r s) :=
  ⟨ecdsaSign_P256 d digest r s, ecdsaSign_P384 d digest r s, ecdsaSign_P521 d digest r s⟩

/-- **T82 over the digit code.** The server's P-256 key is held as its 32 key octets and signed
with `Sign.ecdsaSignKey` (what `Sign.certVerify` calls), whose secret arithmetic runs on
fixed-width digits (T86–T92). For a key that passed the load check (32 octets, `1 ≤ d < n`,
`Sign.ecKeyOk`, T105), it is `Sign.ecdsaSign EC.P256` of the scalar `d` the octets encode, so
every signature it returns verifies under `CurveSpec.Verify` for the public key `d·G` (T82). -/
theorem T82_digits (sk digest : ByteArray) (hs : sk.size = 32) (hd : decodeBE sk < EC.P256.n)
    (r s : ℕ) (h : Sign.ecdsaSignKey sk digest = some (r, s)) :
    Verify CurveSpec.P256 (smul CurveSpec.P256.fa (decodeBE sk) CurveSpec.P256.G) (octets digest) r s := by
  have hp : Sign.isP256 EC.P256 = true := by decide +kernel
  have h' : Sign.ecdsaSign EC.P256 (decodeBE sk) digest = some (r, s) := by
    rw [Sign.ecdsaSign, if_pos hp, ← Sign.ecdsaSignKey_eq sk hs hd]; exact h
  exact (T82_ecdsa_sign _ _ _ _).1 h'

/-- **T83 — RSASSA-PSS signing is correct (RFC 8017 §8.1.1, §9.1.1, §5.2.1).**
"1. EMSA-PSS encoding: … EM = EMSA-PSS-ENCODE (M, modBits − 1). 2. RSA signature: … m = OS2IP
(EM) … s = RSASP1 (K, m) … S = I2OSP (s, k)." For a key `n = p·q` (distinct primes) with
`e·d ≡ 1 (mod lcm(p−1, q−1))`, `Sign.pssEncode` is EMSA-PSS-ENCODE written from the RFC
(`PSS.pssEncode_eq`), RSA decryption inverts encryption (`PSS.rsa_correct`), and every signature
`Sign.pssSign` returns satisfies RFC 8017 §8.1.2 (`PssValid`), so the binaries' own verifier
accepts it (T63). The primality of `p` and `q` is an assumption about the key file: the code
checks the other relations (`PrivKey.KeyOk`), not primality. -/
theorem T83_pss_sign (n e d p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : n = p * q) (hed : e * d % Nat.lcm (p - 1) (q - 1) = 1) (h : RSA.Hash)
    (msg salt sig : ByteArray) (hs : Sign.pssSign n d h msg salt = some sig) :
    Spec.PKCS1.PssValid n e (Spec.RSAProps.hashAlg h) salt.size msg.data.toList sig.data.toList ∧
    RSA.verifyPssSalt ⟨n, e⟩ h salt.size msg sig = true :=
  have hv := PSS.pssSign_valid n e d p q hp hq hpq hn hed h msg salt sig hs
  ⟨hv, (LeanTLS.Requirements.T63_rsa_verify ⟨n, e⟩ h salt.size msg sig).2.2 hv⟩

end LeanTLSMath.Requirements
