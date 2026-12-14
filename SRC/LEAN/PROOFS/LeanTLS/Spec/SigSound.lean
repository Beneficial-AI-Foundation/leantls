import LeanTLS.Curve.Curves
import LeanTLS.Spec.RSAProps
import LeanTLS.Spec.X509Parse
import LeanTLS.Spec.Defs.X509
/-!
# Certificate signature checks meet their specifications

`X509.signedBy` (every signature check of path building) calls `verifyWith`, which dispatches on
the signature algorithm OID and the issuer's key. With T62 (SHA-2), T63 (RSA) and T64 (ECDSA)
this file states what an accepted signature is, for every input: RSASSA-PSS (RFC 8017 §8.1.2),
RSASSA-PKCS1-v1_5 (§8.2.2) or ECDSA on P-256 / P-384 / P-521 (SEC 1 §4.1.4) over the
FIPS 180-4 hash of the to-be-signed octets, with the hash the OID names (RFC 4055 §5,
RFC 5758 §3.2).
-/
namespace LeanTLS.X509
open Spec.PKCS1 Spec.RSAProps

theorem octets_digest (h : RSA.Hash) (m : ByteArray) : Der.octets (h.digest m) = hashOf h m := by
  unfold hashOf; rw [← digest_eq]; rfl

/-- **What an accepted certificate signature is.** -/
theorem verifyWith_sound {key : PubKey} {alg : String} {pss : Option (RSA.Hash × Nat)}
    {m s : ByteArray} (h : verifyWith key alg pss m s = true) :
    (∃ pk hh sLen, key = .rsa pk ∧ alg = OID_RSA_PSS ∧ pss = some (hh, sLen) ∧
      PssValid pk.n pk.e (hashAlg hh) sLen (toL m) (toL s)) ∨
    (∃ pk hh, key = .rsa pk ∧ (alg, hh) ∈ rsaSigAlgs ∧
      Pkcs1Valid pk.n pk.e (hashAlg hh) (toL m) (toL s)) ∨
    (∃ cv pt hh, key = .ec cv pt ∧ (alg, hh) ∈ ecSigAlgs ∧
      ((cv = OID_P256 ∧ EcdsaValid CurveSpec.P256 32 pt s (hashOf hh m)) ∨
       (cv = OID_P384 ∧ EcdsaValid CurveSpec.P384 48 pt s (hashOf hh m)) ∨
       (cv = OID_P521 ∧
        (Pratt.Fermat EC.P521.n → EcdsaValid CurveSpec.P521 66 pt s (hashOf hh m))))) := by
  unfold verifyWith at h
  split at h
  · rename_i hp
    split at h
    · rename_i pk hh sLen
      exact .inl ⟨pk, hh, sLen, rfl, by simpa using hp, rfl, (verifyPssSalt_iff _ _ _ _ _).1 h⟩
    · cases h
  · cases key with
    | rsa pk =>
      cases hr : rsaSigHash alg with
      | none => simp [hr] at h
      | some hh =>
        simp only [hr] at h
        refine .inr (.inl ⟨pk, hh, rfl, ?_, (verifyPkcs1_iff _ _ _ _).1 h⟩)
        revert hr; unfold rsaSigHash rsaSigAlgs; split <;> simp_all
    | ec cv pt =>
      cases he : ecSigHash alg with
      | none => cases hr : rsaSigHash alg <;> simp [hr, he] at h
      | some hh =>
        refine .inr (.inr ⟨cv, pt, hh, rfl, ?_, ?_⟩)
        · revert he; unfold ecSigHash ecSigAlgs; split <;> simp_all
        · cases hc : curveOf cv with
          | none => cases hr : rsaSigHash alg <;> simp [hr, he, hc] at h
          | some c =>
            have h' : EC.verifyDer c pt hh m s = true := by
              cases hr : rsaSigHash alg <;> simpa [hr, he, hc] using h
            unfold curveOf at hc
            split at hc
            · cases hc
              refine .inl ⟨rfl, ?_⟩
              have := (Curve.verifyDer_P256 pt hh m s).1 h'
              rw [octets_digest] at this; exact this
            · cases hc
              refine .inr (.inl ⟨rfl, ?_⟩)
              have := (Curve.verifyDer_P384 pt hh m s).1 h'
              rw [octets_digest] at this; exact this
            · cases hc
              refine .inr (.inr ⟨rfl, fun hn => ?_⟩)
              have := (Curve.verifyDer_P521 hn pt hh m s).1 h'
              rw [octets_digest] at this; exact this
            · cases hc

/-- Every signature check of path building (`signedBy`) is one of the above, on the child's
    to-be-signed octets and signature value. -/
theorem signedBy_sound {c : Cert} {k : PubKey} (h : signedBy c k = true) :
    (∃ pk hh sLen, k = .rsa pk ∧ c.sigAlg = OID_RSA_PSS ∧ c.pss = some (hh, sLen) ∧
      PssValid pk.n pk.e (hashAlg hh) sLen (toL c.tbs) (toL c.signature)) ∨
    (∃ pk hh, k = .rsa pk ∧ (c.sigAlg, hh) ∈ rsaSigAlgs ∧
      Pkcs1Valid pk.n pk.e (hashAlg hh) (toL c.tbs) (toL c.signature)) ∨
    (∃ cv pt hh, k = .ec cv pt ∧ (c.sigAlg, hh) ∈ ecSigAlgs ∧
      ((cv = OID_P256 ∧ EcdsaValid CurveSpec.P256 32 pt c.signature (hashOf hh c.tbs)) ∨
       (cv = OID_P384 ∧ EcdsaValid CurveSpec.P384 48 pt c.signature (hashOf hh c.tbs)) ∨
       (cv = OID_P521 ∧ (Pratt.Fermat EC.P521.n →
          EcdsaValid CurveSpec.P521 66 pt c.signature (hashOf hh c.tbs))))) :=
  verifyWith_sound h

end LeanTLS.X509
