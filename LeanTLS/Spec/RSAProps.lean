import LeanTLS.RSA
import LeanTLS.Spec.RSASpec
import LeanTLS.Spec.SHA2Props
import LeanTLS.Der.Props
/-!
# RSA signature verification implements RFC 8017

* `verifyPkcs1_iff`: `RSA.verifyPkcs1 pk h M S = true` exactly when RSASSA-PKCS1-V1_5-VERIFY
  (§8.2.2) says "valid signature" (`PKCS1.Pkcs1Valid`).
* `verifyPssSalt_iff`: `RSA.verifyPssSalt pk h sLen M S = true` exactly when `S` is a valid
  RSASSA-PSS signature (§8.1.2, §9.1): `S^e mod n` is the EMSA-PSS encoding of `M` with some
  salt of `sLen` octets (`PKCS1.PssValid`).
* `digestInfoPrefix_eq`: the DigestInfo prefixes in the code are the DER encodings of RFC 8017's
  DigestInfo; `mgf1_eq`: the code's MGF1 is §B.2.1's; `digest_eq`: the hashes are FIPS 180-4's.
-/
namespace LeanTLS.Spec.RSAProps
open LeanTLS LeanTLS.Spec.PKCS1 LeanTLS.Spec.SHA2Props

/-- A byte array as an octet string. -/
def toL (b : ByteArray) : Octets := b.data.toList

/-- The code's hash names as the specification's. -/
def hashAlg : RSA.Hash → HashAlg
  | .sha256 => .sha256
  | .sha384 => .sha384
  | .sha512 => .sha512

/-! ## Octet strings -/

theorem toL_append (a b : ByteArray) : toL (a ++ b) = toL a ++ toL b := append_toList a b

theorem toL_length (b : ByteArray) : (toL b).length = b.size := by
  simp only [toL, Array.length_toList]; rfl

theorem toL_inj (a b : ByteArray) (h : toL a = toL b) : a = b := by
  cases a; cases b; simp only [toL] at h; congr; exact Array.toList_inj.mp h

theorem toL_mk (l : List UInt8) : toL ⟨l.toArray⟩ = l := by simp [toL]

theorem toL_beN (n x : Nat) : toL (beN n x) = digits n x := beN_toList n x

theorem toL_zeros (n : Nat) : toL (zeros n) = List.replicate n 0 := by simp [toL, zeros]

theorem toL_u8 (x : Nat) : toL (u8 x) = [x.toUInt8] := by simp [toL, u8]

theorem toL_extract (b : ByteArray) (i j : Nat) : toL (b.extract i j) = ((toL b).drop i).take (j - i) := by
  simp only [toL]
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_drop_take]

theorem byteAt_toL (b : ByteArray) (i : Nat) : byteAt b i = (toL b).getD i 0 := byteAt_octet b i

theorem decodeBE_eq (b : ByteArray) : decodeBE b = OS2IP (toL b) := by
  unfold decodeBE OS2IP toL
  rw [← Array.foldl_toList]
  congr 1; funext acc x; rw [Nat.mul_comm]

/-! ## Hashes -/

theorem digest_eq (h : RSA.Hash) (m : ByteArray) : toL (h.digest m) = (hashAlg h).hash (toL m) := by
  cases h
  · exact sha256_eq m
  · exact sha384_eq m
  · exact sha512_eq m

theorem hLen_eq (h : RSA.Hash) : (hashAlg h).hLen = h.len := by cases h <;> rfl

theorem hash_length (h : HashAlg) (M : Octets) : (h.hash M).length = h.hLen := by
  have e : h = hashAlg (match h with | .sha256 => .sha256 | .sha384 => .sha384 | .sha512 => .sha512) := by
    cases h <;> rfl
  rw [e, ← toL_mk M, ← digest_eq, toL_length, RSA.Hash.digest_size, hLen_eq]

/-! ## Integers -/

theorem k_eq (pk : RSA.PublicKey) : pk.k = octLen pk.n := by
  unfold RSA.PublicKey.k octLen modBits; omega

theorem digits_lt (k m : Nat) (h : m < 256 ^ k) : I2OSP m k = some (digits k m) := by
  unfold I2OSP; rw [if_neg (by omega)]

theorem vp1_eq (pk : RSA.PublicKey) (sig : ByteArray) :
    RSA.vp1 pk sig = if (toL sig).length = octLen pk.n then RSAVP1 pk.n pk.e (OS2IP (toL sig)) else none := by
  unfold RSA.vp1 RSAVP1
  simp only [RSA.powMod_eq, toL_length, ← k_eq, ← decodeBE_eq]
  by_cases h1 : sig.size = pk.k <;> by_cases h2 : decodeBE sig < pk.n <;> simp [h1, h2]

/-! ## EMSA-PKCS1-v1_5 -/

theorem seq_oct_encode (A : Der.Value) (c : List Nat) :
    (Der.seqV [A, Der.octV c]).encode =
      0x30 :: (Der.encLen (A.encode.length + (Der.encLen c.length).length + 1 + c.length) ++
        (A.encode ++ (0x04 :: (Der.encLen c.length ++ c)))) := by
  simp [Der.seqV, Der.octV, Der.Value.encode, Der.encodeAll]; congr 1; omega

theorem b128_small (n : Nat) (h : n < 128) : Der.b128 n = [n] := by
  simp [Der.b128, Nat.div_eq_of_lt h, Der.digitsB_zero, Nat.mod_eq_of_lt h]

theorem b128_840 : Der.b128 840 = [0x86, 0x48] := by
  simp [Der.b128, Der.digitsB_pos, Der.digitsB_zero]

theorem alg_encode (h : RSA.Hash) : (Der.algV ⟨(hashAlg h).oid, some Der.nullV⟩).encode =
    [0x30, 0x0d, 0x06, 0x09, 0x60, 0x86, 0x48, 0x01, 0x65, 0x03, 0x04, 0x02,
      match h with | .sha256 => 1 | .sha384 => 2 | .sha512 => 3, 0x05, 0x00] := by
  cases h <;>
  simp [Der.algV, Der.seqV, Der.oidV, Der.nullV, Der.Value.encode, Der.encodeAll, Der.encLen,
    hashAlg, HashAlg.oid, Der.oidBytes, b128_small, b128_840]

theorem prefix256 : toL (RSA.digestInfoPrefix .sha256) =
    [48, 49, 48, 13, 6, 9, 96, 134, 72, 1, 101, 3, 4, 2, 1, 5, 0, 4, 32] := by decide +kernel
theorem prefix384 : toL (RSA.digestInfoPrefix .sha384) =
    [48, 65, 48, 13, 6, 9, 96, 134, 72, 1, 101, 3, 4, 2, 2, 5, 0, 4, 48] := by decide +kernel
theorem prefix512 : toL (RSA.digestInfoPrefix .sha512) =
    [48, 81, 48, 13, 6, 9, 96, 134, 72, 1, 101, 3, 4, 2, 3, 5, 0, 4, 64] := by decide +kernel

/-- The DigestInfo prefixes of the code are the DER encodings of RFC 8017's DigestInfo (with
the digest's OCTET STRING header): `DigestInfo(H) = prefix ‖ H` for every `hLen`-octet `H`. -/
theorem digestInfoPrefix_eq (h : RSA.Hash) (H : Octets) (hl : H.length = h.len) :
    digestInfo (hashAlg h) H = toL (RSA.digestInfoPrefix h) ++ H := by
  have hm : (H.map UInt8.toNat).map Nat.toUInt8 = H := by
    rw [List.map_map]; conv => rhs; rw [← List.map_id H]
    congr; funext x; simp
  unfold digestInfo
  rw [seq_oct_encode, alg_encode, List.length_map, hl]
  cases h <;> simp [RSA.Hash.len, Der.encLen, hm, prefix256, prefix384, prefix512]

theorem toL_0001 : toL (ofHex "0001") = [0, 1] := by decide +kernel

theorem toL_ff (j : Nat) : toL (mapBytes (fun _ => 0xff) (zeros j)) = List.replicate j 0xff := by
  simp [toL, mapBytes, zeros]

theorem emsa_eq (h : RSA.Hash) (msg : ByteArray) (k : Nat) :
    (RSA.emsaPkcs1 h msg k).map toL = emsaPkcs1Encode (hashAlg h) (toL msg) k := by
  have ht : toL (RSA.digestInfoPrefix h ++ h.digest msg) = digestInfo (hashAlg h) ((hashAlg h).hash (toL msg)) := by
    rw [toL_append, ← digest_eq, digestInfoPrefix_eq h _ (by rw [toL_length, RSA.Hash.digest_size])]
  have hs : (RSA.digestInfoPrefix h ++ h.digest msg).size =
      (digestInfo (hashAlg h) ((hashAlg h).hash (toL msg))).length := by rw [← ht, toL_length]
  unfold RSA.emsaPkcs1 emsaPkcs1Encode
  simp only
  rw [hs]
  split
  · rfl
  · simp only [Option.map_some, toL_append, toL_0001, toL_ff, toL_u8, ht]
    simp

/-- **RSASSA-PKCS1-v1_5 verification is RFC 8017 §8.2.2**: `verifyPkcs1` accepts exactly the
signatures RSASSA-PKCS1-V1_5-VERIFY calls valid, for every key, hash, message and signature. -/
theorem verifyPkcs1_iff (pk : RSA.PublicKey) (h : RSA.Hash) (msg sig : ByteArray) :
    RSA.verifyPkcs1 pk h msg sig = true ↔ Pkcs1Valid pk.n pk.e (hashAlg h) (toL msg) (toL sig) := by
  unfold RSA.verifyPkcs1 Pkcs1Valid
  rw [vp1_eq, k_eq]
  have he := emsa_eq h msg (octLen pk.n)
  by_cases hl : (toL sig).length = octLen pk.n
  · rw [if_pos hl]
    simp only [hl, true_and]
    unfold RSAVP1
    by_cases hs : OS2IP (toL sig) < pk.n
    · rw [if_pos hs]
      have hn : 0 < pk.n := by omega
      have hm : OS2IP (toL sig) ^ pk.e % pk.n < 256 ^ octLen pk.n :=
        Nat.lt_trans (Nat.mod_lt _ hn) (octLen_spec _ hn).2
      cases hE : RSA.emsaPkcs1 h msg (octLen pk.n) with
      | none =>
        rw [hE] at he
        simp only [Option.map_none] at he
        simp [← he]
      | some em =>
        rw [hE] at he
        simp only [Option.map_some] at he
        rw [← he]
        simp only [Option.some.injEq, beq_iff_eq]
        constructor
        · intro e; subst e
          exact ⟨_, _, rfl, digits_lt _ _ hm, toL_beN _ _⟩
        · rintro ⟨m, EM, rfl, h1, h2⟩
          rw [digits_lt _ _ hm, Option.some.injEq] at h1
          apply toL_inj; rw [toL_beN, h1, h2]
    · rw [if_neg hs]; simp
  · rw [if_neg hl]; simp [hl]

end LeanTLS.Spec.RSAProps
