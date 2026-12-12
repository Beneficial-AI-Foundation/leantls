import Mathlib.FieldTheory.Finite.Basic
import LeanTLS.Sign
import LeanTLS.Spec.RSAProps
import LeanTLS.Der.Sec1
/-!
# RSASSA-PSS signing is correct (RFC 8017 §8.1.1, §9.1.1)

* `pssEncode_eq`: the signer's encoding `Sign.pssEncode` is RFC 8017 §9.1.1 EMSA-PSS-ENCODE
  (`Spec.PKCS1.emsaPssEncode`) with `emBits = modBits − 1`, for every message and salt;
* `rsa_correct`: for `n = p·q` with distinct primes and `e·d ≡ 1 (mod lcm(p−1, q−1))`,
  `(m^d)^e ≡ m (mod n)` (Fermat's little theorem and the Chinese remainder theorem, from Mathlib);
* `pssSign_valid`: every signature `Sign.pssSign n d h msg salt` returns satisfies `PssValid`
  (RFC 8017 §8.1.2 verification) for the public key `(n, e)` and salt length `salt.size`.

The signer does not check that `p` and `q` are prime (`PrivKey.KeyOk` checks `n = p·q` and the
exponent relation); the theorem assumes it. The server's key loading also checks a test signature
with the verifier (`PrivKey.matches`).
-/
namespace LeanTLSMath.PSS
open LeanTLS LeanTLS.Spec.PKCS1 LeanTLS.Spec.RSAProps

/-- `topMask` of the code is `clearTop` (`j = 8·emLen − emBits < 8`). -/
theorem pssEncode_eq (n : ℕ) (h : RSA.Hash) (msg salt : ByteArray) :
    (Sign.pssEncode n h msg salt).map toL =
      emsaPssEncode (hashAlg h) (toL msg) (modBits n - 1) (toL salt) := by
  unfold Sign.pssEncode emsaPssEncode modBits
  simp only [hLen_eq, toL_length]
  split
  · rfl
  rename_i hlen
  simp only [Option.map_some, Option.some.injEq]
  have hj : 8 * ((Nat.log2 n + 1 - 1 + 7) / 8) - (Nat.log2 n + 1 - 1) < 8 := by omega
  rw [toL_append, toL_append, toL_set0, byteAt_toL, set_clear _ hj, toL_xorWith, mgf1_eq,
    toL_append, toL_append, toL_zeros, toL_u8, digest_eq, toL_append, toL_append, toL_zeros,
    digest_eq]
  · rfl
  · simp only [ByteArray.size_append, zeros_size, mgf1_size]
    show _ + 1 + _ ≤ _
    omega

/-- **RSA correctness**: `(m^d mod n)^e mod n = m` for `m < n`. -/
theorem rsa_correct (n e d p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hn : n = p * q)
    (hed : e * d % Nat.lcm (p - 1) (q - 1) = 1) (m : ℕ) (hm : m < n) :
    (m ^ d % n) ^ e % n = m := by
  have hpow : ∀ r : ℕ, r.Prime → (r - 1) ∣ Nat.lcm (p - 1) (q - 1) →
      m ^ (e * d) ≡ m [MOD r] := by
    intro r hr hdvd
    haveI := Fact.mk hr
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    by_cases h0 : (m : ZMod r) = 0
    · rw [h0, zero_pow]
      intro he; rw [he] at hed; simp at hed
    · obtain ⟨t, ht⟩ := hdvd
      have hed' : e * d = 1 + (r - 1) * (t * (e * d / Nat.lcm (p - 1) (q - 1))) := by
        have h := Nat.div_add_mod (e * d) (Nat.lcm (p - 1) (q - 1))
        rw [hed] at h
        conv_lhs => rw [← h]
        rw [ht]; ring
      rw [hed', pow_add, pow_one, pow_mul, ZMod.pow_card_sub_one_eq_one h0, one_pow, mul_one]
  have h1 := hpow p hp (Nat.dvd_lcm_left _ _)
  have h2 := hpow q hq (Nat.dvd_lcm_right _ _)
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hp hq).2 hpq
  have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h1, h2⟩
  rw [← hn] at hmod
  rw [← Nat.pow_mod, ← pow_mul, mul_comm d e, hmod, Nat.mod_eq_of_lt hm]

theorem clearTop_lt_nat : ∀ j < 8, ∀ n < 256, (clearTop j n.toUInt8).toNat < 2 ^ (8 - j) := by
  decide +kernel

theorem clearTop_lt (j : ℕ) (hj : j < 8) (x : UInt8) : (clearTop j x).toNat < 2 ^ (8 - j) := by
  have := clearTop_lt_nat j hj x.toNat x.toNat_lt
  simpa using this

theorem os2ip_foldl : ∀ (L : Octets) (acc : ℕ),
    L.foldl (fun acc x => 256 * acc + x.toNat) acc = acc * 256 ^ L.length + OS2IP L
  | [], acc => by simp [OS2IP]
  | x :: L, acc => by
    simp only [List.foldl_cons, OS2IP]
    rw [os2ip_foldl L, os2ip_foldl L (256 * 0 + x.toNat)]
    simp only [List.length_cons, pow_succ]
    ring

theorem os2ip_append (a b : Octets) : OS2IP (a ++ b) = OS2IP a * 256 ^ b.length + OS2IP b := by
  unfold OS2IP
  rw [List.foldl_append, os2ip_foldl b]
  rfl

theorem os2ip_lt : ∀ L : Octets, OS2IP L < 256 ^ L.length
  | [] => by simp [OS2IP]
  | x :: L => by
    have e : OS2IP (x :: L) = OS2IP [x] * 256 ^ L.length + OS2IP L := os2ip_append [x] L
    have hx : OS2IP [x] = x.toNat := by simp [OS2IP]
    rw [e, hx, List.length_cons, pow_succ]
    have := os2ip_lt L
    have := x.toNat_lt
    nlinarith

/-- The shape of EMSA-PSS-ENCODE's output: `emLen` octets, and as an integer below `2^emBits`
(the leftmost `8·emLen − emBits` bits are cleared). -/
theorem emsa_shape (h : HashAlg) (M : Octets) (emBits : ℕ) (salt EM : Octets)
    (hE : emsaPssEncode h M emBits salt = some EM) :
    EM.length = (emBits + 7) / 8 ∧ OS2IP EM < 2 ^ emBits := by
  unfold emsaPssEncode at hE
  dsimp only at hE
  split at hE
  · cases hE
  rename_i hlen
  simp only [Option.some.injEq] at hE
  subst hE
  have hX := xorOctets_length (List.replicate ((emBits + 7) / 8 - salt.length - h.hLen - 2) 0 ++
    [0x01] ++ salt) (MGF1 h (h.hash (List.replicate 8 0 ++ h.hash M ++ salt))
      ((emBits + 7) / 8 - h.hLen - 1))
  rw [MGF1_length] at hX
  simp only [List.length_append, List.length_replicate, List.length_cons, List.length_nil] at hX
  have hH := hash_length h (List.replicate 8 0 ++ h.hash M ++ salt)
  generalize xorOctets _ _ = X at hX ⊢
  generalize h.hash (List.replicate 8 0 ++ h.hash M ++ salt) = H at hH ⊢
  cases X with
  | nil => simp at hX; omega
  | cons x r =>
    simp only [List.length_cons] at hX
    simp only [clearLeftmost, List.cons_append, List.length_cons, List.length_append,
      List.length_nil, hH]
    refine ⟨by omega, ?_⟩
    have e : OS2IP (clearTop (8 * ((emBits + 7) / 8) - emBits) x :: (r ++ H ++ [0xbc])) =
        OS2IP [clearTop (8 * ((emBits + 7) / 8) - emBits) x] * 256 ^ (r ++ H ++ [0xbc]).length +
          OS2IP (r ++ H ++ [0xbc]) := os2ip_append [_] _
    rw [e]
    have hc : OS2IP [clearTop (8 * ((emBits + 7) / 8) - emBits) x] <
        2 ^ (8 - (8 * ((emBits + 7) / 8) - emBits)) := by
      simp only [OS2IP, List.foldl_cons, List.foldl_nil, Nat.mul_zero, Nat.zero_add]
      exact clearTop_lt _ (by omega) x
    have hr := os2ip_lt (r ++ H ++ [0xbc])
    generalize OS2IP [clearTop (8 * ((emBits + 7) / 8) - emBits) x] = c at hc ⊢
    generalize OS2IP (r ++ H ++ [0xbc]) = R at hr ⊢
    have hL : (r ++ H ++ [0xbc]).length = (emBits + 7) / 8 - 1 := by
      simp only [List.length_append, List.length_cons, List.length_nil, hH]; omega
    rw [hL] at hr ⊢
    have h256 : (256 : ℕ) ^ ((emBits + 7) / 8 - 1) = 2 ^ (8 * ((emBits + 7) / 8 - 1)) := by
      rw [pow_mul]; norm_num
    rw [h256] at hr ⊢
    have hexp : emBits = (8 - (8 * ((emBits + 7) / 8) - emBits)) + 8 * ((emBits + 7) / 8 - 1) := by
      omega
    calc c * 2 ^ (8 * ((emBits + 7) / 8 - 1)) + R
        < (c + 1) * 2 ^ (8 * ((emBits + 7) / 8 - 1)) := by nlinarith
      _ ≤ 2 ^ (8 - (8 * ((emBits + 7) / 8) - emBits)) * 2 ^ (8 * ((emBits + 7) / 8 - 1)) :=
          Nat.mul_le_mul_right _ hc
      _ = 2 ^ emBits := by rw [← pow_add, ← hexp]

/-- **RSASSA-PSS signing is correct**: for a key with `n = p·q` (distinct primes) and
`e·d ≡ 1 (mod lcm(p−1, q−1))`, every signature `Sign.pssSign` returns verifies under RFC 8017
§8.1.2 (`PssValid`) with the salt length used. -/
theorem pssSign_valid (n e d p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hn : n = p * q) (hed : e * d % Nat.lcm (p - 1) (q - 1) = 1) (h : RSA.Hash)
    (msg salt sig : ByteArray) (hs : Sign.pssSign n d h msg salt = some sig) :
    PssValid n e (hashAlg h) salt.size (toL msg) (toL sig) := by
  rw [Sign.pssSign_eq_ref] at hs
  unfold Sign.pssSignRef at hs
  have hEM := pssEncode_eq n h msg salt
  cases he : Sign.pssEncode n h msg salt with
  | none => rw [he] at hs; cases hs
  | some em =>
  rw [he, Option.map_some, Option.some.injEq] at hs
  rw [he, Option.map_some] at hEM
  obtain ⟨hlen, hlt⟩ := emsa_shape _ _ _ _ _ hEM.symm
  have hn0 : 0 < n := by rw [hn]; exact Nat.mul_pos hp.pos hq.pos
  have hmn : decodeBE em < n := by
    rw [decodeBE_eq]
    exact lt_of_lt_of_le hlt (modBits_spec n hn0).1
  have hk : (Nat.log2 n + 8) / 8 = octLen n := by unfold octLen modBits; omega
  obtain ⟨-, hnk⟩ := octLen_spec n hn0
  subst hs
  refine ⟨?_, decodeBE em, toL em, toL salt, ?_, ?_, toL_length _, hEM.symm⟩
  · rw [toL_length, beN_size, hk]
  · rw [← decodeBE_eq, Der.decodeBE_beN, RSA.powMod_eq, hk]
    have hlt' : decodeBE em ^ d % n < 256 ^ octLen n := lt_trans (Nat.mod_lt _ hn0) hnk
    unfold RSAVP1
    rw [Nat.mod_eq_of_lt hlt', if_pos (Nat.mod_lt _ hn0), rsa_correct n e d p q hp hq hpq hn hed _ hmn]
  · have hsz : em.size = (modBits n - 1 + 7) / 8 := by rw [← toL_length, hlen]
    have hb : decodeBE em < 256 ^ ((modBits n - 1 + 7) / 8) := by
      rw [← hsz, decodeBE_eq, ← toL_length]; exact os2ip_lt _
    rw [digits_lt _ _ hb, ← toL_beN, ← hsz, Der.beN_decodeBE]

end LeanTLSMath.PSS
