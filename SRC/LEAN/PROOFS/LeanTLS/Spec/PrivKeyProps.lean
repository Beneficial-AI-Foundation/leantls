import LeanTLS.Sign
import LeanTLS.Der.PrivKeyProps
import LeanTLS.Spec.PemProps
/-!
# Loading a private key: what is accepted

The server's key loaders (`Sign.parseRsa`, `parseSec1`, `parsePkcs8`, `parsePrivateKeyPem`,
used by `Server.Identity.ofPem`) read keys only through the proved DER decoders
(`LeanTLS.Der.PrivKeyProps`) and the proved PEM parser (`LeanTLS.Spec.PemProps`):
* `rsaKeyOfDer_iff`: a PKCS#1 key is accepted exactly when the octets are the DER encoding of an
  `RSAPrivateKey` (two-prime) whose `(n, e, d, p, q)` pass `PrivKey.consistent`, and the key is
  `.rsa n e d p q`;
* `ecKeyOfDer_ok`: an accepted SEC 1 key is the DER encoding of an `ECPrivateKey` with a 32-octet
  private key, curve P-256 or absent; the scalar is the big-endian value of those 32 octets,
  the public point is `d · G`, and an embedded public key equals it;
* `parsePkcs8_ok`: an accepted PKCS#8 key is the DER encoding of a `PrivateKeyInfo` (v1 or v2, no
  attributes) for `rsaEncryption` (NULL parameters) or `id-ecPublicKey` / `secp256r1`, and the
  inner key is accepted by the matching loader;
* `parsePrivateKeyPem_ok`: a PEM key file is valid strict PEM with exactly one private-key block.
Every accepted key satisfies `PrivKey.KeyOk` (`consistent_keyOk`).
-/
namespace LeanTLS.Sign
open LeanTLS.Der

theorem ne_and_ne {α : Type} [DecidableEq α] (x a b : α) (h : ¬ (x ≠ a ∧ x ≠ b)) : x = a ∨ x = b := by
  by_cases h1 : x = a
  · exact .inl h1
  · exact .inr (Classical.byContradiction fun h2 => h ⟨h1, h2⟩)

/-- **PKCS#1 RSAPrivateKey (RFC 8017 A.1.2)**. -/
theorem rsaKeyOfDer_iff (s : List Nat) (k : PrivKey) :
    rsaKeyOfDer s = .ok k ↔ ∃ v : RsaPriv, (rsaPrivV v).WF ∧ s = (rsaPrivV v).encode ∧
      k = .rsa v.n v.e v.d v.p v.q ∧ crtOk v = true ∧ k.consistent = true := by
  unfold rsaKeyOfDer
  constructor
  · intro h
    split at h
    · cases h
    · rename_i v hv
      obtain ⟨hwf, rfl⟩ := (parseRsaPriv_iff _ _).mp hv
      dsimp only at h
      split at h
      · rename_i hc
        cases h
        simp only [Bool.and_eq_true] at hc
        exact ⟨v, hwf, rfl, rfl, hc.1, hc.2⟩
      · cases h
  · rintro ⟨v, hwf, rfl, rfl, hcrt, hc⟩
    rw [(parseRsaPriv_iff _ _).mpr ⟨hwf, rfl⟩]
    simp only [hc, hcrt, Bool.and_self, ↓reduceIte]

theorem parseRsa_ok (b : ByteArray) (k : PrivKey) (h : parseRsa b = .ok k) :
    ∃ v : RsaPriv, (rsaPrivV v).WF ∧ octets b = (rsaPrivV v).encode ∧
      k = .rsa v.n v.e v.d v.p v.q ∧ crtOk v = true ∧ k.KeyOk := by
  obtain ⟨v, hwf, he, rfl, hcrt, hc⟩ := (rsaKeyOfDer_iff _ _).mp h
  exact ⟨v, hwf, he, rfl, hcrt, consistent_keyOk _ hc⟩

/-- **SEC 1 ECPrivateKey (RFC 5915 §3)**. -/
theorem ecKeyOfDer_ok (s : List Nat) (k : PrivKey) (h : ecKeyOfDer s = .ok k) :
    ∃ (v : EcPriv) (q : ByteArray), v.WF ∧ (ecPrivV v).WF ∧ s = (ecPrivV v).encode ∧
      v.key.length = 32 ∧ (v.curve = none ∨ v.curve = some oidP256) ∧
      k = .ec (toBytes v.key) q ∧ k.KeyOk ∧ (v.pub = none ∨ v.pub = some ⟨0, octets q⟩) := by
  unfold ecKeyOfDer at h
  split at h
  · cases h
  · rename_i v hv
    obtain ⟨hw, hwf, rfl⟩ := (parseEcPriv_iff _ _).mp hv
    dsimp only at h
    split at h
    · cases h
    · rename_i hcur
      split at h
      · cases h
      · rename_i hlen
        split at h
        · cases h
        · rename_i q hq
          split at h
          · cases h
          · rename_i hcons
            split at h
            · cases h
            · rename_i hpub
              cases h
              refine ⟨v, q, hw, hwf, rfl, by simpa using hlen, ne_and_ne _ _ _ hcur, rfl,
                consistent_keyOk _ (by simpa using hcons), ne_and_ne _ _ _ hpub⟩

theorem parseSec1_ok (b : ByteArray) (k : PrivKey) (h : parseSec1 b = .ok k) :
    ∃ (v : EcPriv) (q : ByteArray), v.WF ∧ (ecPrivV v).WF ∧ octets b = (ecPrivV v).encode ∧
      v.key.length = 32 ∧ (v.curve = none ∨ v.curve = some oidP256) ∧
      k = .ec (toBytes v.key) q ∧ k.KeyOk ∧ (v.pub = none ∨ v.pub = some ⟨0, octets q⟩) :=
  ecKeyOfDer_ok _ _ h

/-- **PKCS#8 PrivateKeyInfo (RFC 5208 §5, RFC 5958 §2)**. -/
theorem parsePkcs8_ok (b : ByteArray) (k : PrivKey) (h : parsePkcs8 b = .ok k) :
    ∃ v : Pkcs8, v.WF ∧ (pkcs8V v).WF ∧ octets b = (pkcs8V v).encode ∧
      ((v.alg = rsaAlg ∧ rsaKeyOfDer v.key = .ok k) ∨
       (v.alg = ecP256Alg ∧ ecKeyOfDer v.key = .ok k)) := by
  unfold parsePkcs8 at h
  split at h
  · cases h
  · rename_i v hv
    obtain ⟨hw, hwf, he⟩ := (parsePkcs8_iff _ _).mp hv
    refine ⟨v, hw, hwf, he, ?_⟩
    split at h
    · rename_i ha; exact .inl ⟨(isRsaAlg_iff _).mp ha, h⟩
    · split at h
      · rename_i ha; exact .inr ⟨(isEcP256Alg_iff _).mp ha, h⟩
      · split at h <;> cases h

theorem keyOfBlock_ok (lab : List UInt8) (der : ByteArray) (k : PrivKey)
    (h : keyOfBlock lab der = some (.ok k)) :
    (lab = "PRIVATE KEY".toUTF8.toList ∧ parsePkcs8 der = .ok k) ∨
    (lab = "EC PRIVATE KEY".toUTF8.toList ∧ parseSec1 der = .ok k) ∨
    (lab = "RSA PRIVATE KEY".toUTF8.toList ∧ parseRsa der = .ok k) := by
  unfold keyOfBlock at h
  split at h
  · rename_i hl; simp only [Option.some.injEq] at h; exact .inl ⟨hl, h⟩
  · split at h
    · rename_i hl; simp only [Option.some.injEq] at h; exact .inr (.inl ⟨hl, h⟩)
    · split at h
      · rename_i hl; simp only [Option.some.injEq] at h; exact .inr (.inr ⟨hl, h⟩)
      · cases h

/-- **Key file**: an accepted PEM key file is valid strict PEM (`Pem.parse`, `Spec.Pem.parse_iff`)
and has exactly one private-key block, whose loader (`keyOfBlock_ok`) returned the key. -/
theorem parsePrivateKeyPem_ok (pem : String) (k : PrivKey) (h : parsePrivateKeyPem pem = .ok k) :
    ∃ bs, Pem.parse pem.toUTF8.toList = some bs ∧
      bs.filterMap (fun p => keyOfBlock p.1 ⟨p.2.toArray⟩) = [.ok k] := by
  unfold parsePrivateKeyPem at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i bs hbs
      refine ⟨bs, hbs, ?_⟩
      split at h
      · rename_i r hr; rw [hr, h]
      · cases h
      · cases h

end LeanTLS.Sign

namespace LeanTLS.X509
open LeanTLS.Spec.Pem

/-- **Certificate bundles (RFC 7468)**: `pemCertsE` accepts a file exactly when it is valid strict
PEM (`Spec.Pem.parse_iff`: explanatory text lines without `-----` and well-formed blocks), and
returns the contents of its `CERTIFICATE` blocks, in file order. -/
theorem pemCertsE_iff (pem : String) (ds : List ByteArray) :
    pemCertsE pem = .ok ds ↔
      ∃ segs : List Seg, (∀ x ∈ segs, x.WF) ∧
        (Pem.splitLF pem.toUTF8.toList).map Pem.stripCR = segs.flatMap Seg.lines ∧
        ds = ((blocksOf segs).filter (·.1 == "CERTIFICATE".toUTF8.toList)).map
          fun p => ⟨p.2.toArray⟩ := by
  unfold pemCertsE
  constructor
  · intro h
    split at h
    · rename_i ds' hds
      cases h
      obtain ⟨bs, hp, rfl⟩ := (blocksWith_iff _ _ _).mp hds
      obtain ⟨segs, hw, hl, rfl⟩ := (parse_iff _ _).mp hp
      exact ⟨segs, hw, hl, rfl⟩
    · cases h
  · rintro ⟨segs, hw, hl, rfl⟩
    have hp : Pem.parse pem.toUTF8.toList = some (blocksOf segs) := (parse_iff _ _).mpr ⟨segs, hw, hl, rfl⟩
    rw [(blocksWith_iff _ _ _).mpr ⟨_, hp, rfl⟩]

/-- `pemCerts` is `pemCertsE` on valid files, and `[]` otherwise. -/
theorem pemCerts_eq (pem : String) :
    pemCerts pem = match pemCertsE pem with | .ok ds => ds | .error _ => [] := rfl

end LeanTLS.X509
