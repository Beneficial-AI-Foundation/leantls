import LeanTLS.Der.PrivKey
import LeanTLS.Der.X509Props
/-!
# The private-key decoders accept exactly the specified encodings

`decRsaPriv_iff`, `decEcPriv_iff`, `decPkcs8_iff`: each decoder returns `k` exactly when the value
is the specification's encoding of `k` (and `k` meets its conditions). `parseWith_iff` lifts this
to octets: `parseWith dec s = some k` exactly when `s` is the DER encoding of that value.
-/
namespace LeanTLS.Der

theorem decRsaPriv_iff (v : Value) (k : RsaPriv) : decRsaPriv v = some k ↔ v = rsaPrivV k := by
  constructor
  · intro h
    unfold decRsaPriv at h
    split at h
    · split at h
      · rename_i h0
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at h
        obtain ⟨n, hn, e, he, d, hd, p, hp, q, hq, dp, hdp, dq, hdq, qi, hqi, rfl⟩ := h
        rw [asNat_iff] at h0 hn he hd hp hq hdp hdq hqi
        subst_vars; rfl
      · cases h
    · cases h
  · rintro rfl
    have h0 : asNat (intV 0) = some 0 := asNat_intV 0
    simp [decRsaPriv, rsaPrivV, seqV, asNat_intV, h0]

theorem decCurve_iff (v : Value) (o : List Nat) :
    decCurve v = some o ↔ OidWF o ∧ v = .cons 0xa0 [oidV o] := by
  constructor
  · intro h
    unfold decCurve at h
    split at h
    · obtain ⟨hw, rfl⟩ := (asOid_iff _ _).mp h; exact ⟨hw, rfl⟩
    · cases h
  · rintro ⟨hw, rfl⟩
    simp [decCurve, asOid_oidV _ hw]

theorem decPubBits_iff (v : Value) (b : BitStr) :
    decPubBits v = some b ↔ b.WF ∧ v = .cons 0xa1 [bitsV b] := by
  constructor
  · intro h
    unfold decPubBits at h
    split at h
    · obtain ⟨hw, rfl⟩ := (asBits_iff _ _).mp h; exact ⟨hw, rfl⟩
    · cases h
  · rintro ⟨hw, rfl⟩
    simp [decPubBits, asBits_bitsV _ hw]

theorem decEcPriv_iff (v : Value) (k : EcPriv) : decEcPriv v = some k ↔ k.WF ∧ v = ecPrivV k := by
  constructor
  · intro h
    unfold decEcPriv at h
    split at h
    · rename_i v0 kv rest
      split at h
      · rename_i h0
        rw [asNat_iff] at h0; subst h0
        cases hk : asOct kv with
        | none => rw [hk] at h; cases h
        | some key =>
          obtain rfl := (asOct_iff _ _).mp hk
          rw [hk] at h
          simp only [Option.bind_some] at h
          split at h
          · rename_i c rest' hc
            split at h
            · rename_i p hp
              cases h
              rcases (optF_iff _ _ _ _ _).mp hc with ⟨rfl, rfl, -⟩ | ⟨a, w, rfl, rfl, -, hw⟩
              · rcases (optF_iff _ _ _ _ _).mp hp with ⟨rfl, rfl, -⟩ | ⟨b, u, rfl, rfl, -, hu⟩
                · exact ⟨⟨by simp, by simp⟩, rfl⟩
                · obtain ⟨hbw, rfl⟩ := (decPubBits_iff _ _).mp hu
                  refine ⟨⟨by simp, by simp [hbw]⟩, rfl⟩
              · obtain ⟨haw, rfl⟩ := (decCurve_iff _ _).mp hw
                rcases (optF_iff _ _ _ _ _).mp hp with ⟨rfl, rfl, -⟩ | ⟨b, u, rfl, rfl, -, hu⟩
                · exact ⟨⟨by simp [haw], by simp⟩, rfl⟩
                · obtain ⟨hbw, rfl⟩ := (decPubBits_iff _ _).mp hu
                  refine ⟨⟨by simp [haw], by simp [hbw]⟩, rfl⟩
            · cases h
          · cases h
      · cases h
    · cases h
  · rintro ⟨⟨hc, hp⟩, rfl⟩
    obtain ⟨key, c, p⟩ := k
    have h1 : asNat (intV 1) = some 1 := asNat_intV 1
    cases c with
    | none =>
      cases p with
      | none => simp [decEcPriv, ecPrivV, seqV, h1, asOct_octV, optF]
      | some b =>
        simp [decEcPriv, ecPrivV, seqV, h1, asOct_octV, optF, Value.tag, decPubBits,
          asBits_bitsV _ (hp b rfl)]
    | some o =>
      cases p with
      | none =>
        simp [decEcPriv, ecPrivV, seqV, h1, asOct_octV, optF, Value.tag, decCurve,
          asOid_oidV _ (hc o rfl)]
      | some b =>
        simp [decEcPriv, ecPrivV, seqV, h1, asOct_octV, optF, Value.tag, decCurve,
          asOid_oidV _ (hc o rfl), decPubBits, asBits_bitsV _ (hp b rfl)]

theorem decPkcs8_iff (v : Value) (k : Pkcs8) : decPkcs8 v = some k ↔ k.WF ∧ v = pkcs8V k := by
  constructor
  · intro h
    unfold decPkcs8 at h
    split at h
    · rename_i v0 a k0
      cases hv : asNat v0 with
      | none => rw [hv] at h; cases h
      | some ver =>
        rw [hv] at h; simp only [Option.bind_some] at h
        split at h
        · rename_i hver
          cases ha : decAlg a with
          | none => rw [ha] at h; cases h
          | some alg =>
            rw [ha] at h; simp only [Option.bind_some] at h
            cases hk : asOct k0 with
            | none => rw [hk] at h; cases h
            | some key =>
              rw [hk] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
              rw [asNat_iff] at hv
              obtain ⟨haw, rfl⟩ := (decAlg_iff _ _).mp ha
              obtain rfl := (asOct_iff _ _).mp hk
              subst hv
              exact ⟨⟨hver, haw⟩, rfl⟩
        · cases h
    · cases h
  · rintro ⟨⟨hver, haw⟩, rfl⟩
    simp [decPkcs8, pkcs8V, seqV, asNat_intV, (decAlg_iff _ _).mpr ⟨haw, rfl⟩, asOct_octV, hver]

/-- Octets are accepted exactly when they are the DER encoding of an accepted value. -/
theorem parseWith_iff {α : Type} (dec : Value → Option α) (W : α → Prop) (spec : α → Value)
    (hdec : ∀ v k, dec v = some k ↔ W k ∧ v = spec k) (s : List Nat) (k : α) :
    parseWith dec s = some k ↔ W k ∧ (spec k).WF ∧ s = (spec k).encode := by
  unfold parseWith
  constructor
  · intro h
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨v, hv, hk⟩ := h
    obtain ⟨hwf, rfl⟩ := (decode_iff _ _).mp hv
    obtain ⟨hw, rfl⟩ := (hdec _ _).mp hk
    exact ⟨hw, hwf, rfl⟩
  · rintro ⟨hw, hwf, rfl⟩
    rw [(decode_iff _ _).mpr ⟨hwf, rfl⟩, Option.bind_some]
    exact (hdec _ _).mpr ⟨hw, rfl⟩

/-- **PKCS#1 RSAPrivateKey (RFC 8017 A.1.2)**. -/
theorem parseRsaPriv_iff (s : List Nat) (k : RsaPriv) :
    parseWith decRsaPriv s = some k ↔ (rsaPrivV k).WF ∧ s = (rsaPrivV k).encode := by
  rw [parseWith_iff decRsaPriv (fun _ => True) rsaPrivV (fun v k => by simp [decRsaPriv_iff])]
  simp

/-- **SEC 1 ECPrivateKey (RFC 5915 §3)**. -/
theorem parseEcPriv_iff (s : List Nat) (k : EcPriv) :
    parseWith decEcPriv s = some k ↔ k.WF ∧ (ecPrivV k).WF ∧ s = (ecPrivV k).encode :=
  parseWith_iff decEcPriv EcPriv.WF ecPrivV decEcPriv_iff s k

/-- **PKCS#8 PrivateKeyInfo (RFC 5208 §5, RFC 5958 §2)**. -/
theorem parsePkcs8_iff (s : List Nat) (k : Pkcs8) :
    parseWith decPkcs8 s = some k ↔ k.WF ∧ (pkcs8V k).WF ∧ s = (pkcs8V k).encode :=
  parseWith_iff decPkcs8 Pkcs8.WF pkcs8V decPkcs8_iff s k

theorem isRsaAlg_iff (a : AlgId) : isRsaAlg a = true ↔ a = rsaAlg := by
  obtain ⟨oid, params⟩ := a
  constructor
  · intro h
    simp only [isRsaAlg, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · rfl
    · cases h
  · intro h; cases h; rfl

theorem isEcP256Alg_iff (a : AlgId) : isEcP256Alg a = true ↔ a = ecP256Alg := by
  obtain ⟨oid, params⟩ := a
  constructor
  · intro h
    simp only [isEcP256Alg, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h⟩ := h
    split at h
    · simp only [beq_iff_eq] at h
      subst h; rfl
    · cases h
  · intro h; cases h; simp [isEcP256Alg, ecP256Alg, oidV]

end LeanTLS.Der
