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

/-! ## EMSA-PSS: the RFC's verification accepts exactly the encodings -/

theorem and_xor_distrib (x y m : UInt8) : (x ^^^ y) &&& m = (x &&& m) ^^^ (y &&& m) := by
  apply UInt8.toBitVec_inj.mp
  simp only [UInt8.toBitVec_and, UInt8.toBitVec_xor]
  ext i hi
  simp only [BitVec.getElem_and, BitVec.getElem_xor]
  cases x.toBitVec[i] <;> cases y.toBitVec[i] <;> cases m.toBitVec[i] <;> rfl

theorem clearTop_mask_nat : ∀ n < 256, ∀ j < 8,
    clearTop j n.toUInt8 = n.toUInt8 &&& ((0xff : UInt8) >>> j.toUInt8) := by decide +kernel

theorem clearTop_mask (j : Nat) (hj : j < 8) (x : UInt8) :
    clearTop j x = x &&& ((0xff : UInt8) >>> j.toUInt8) := by
  have := clearTop_mask_nat x.toNat x.toNat_lt j hj
  simpa using this

theorem clearTop_idem (j : Nat) (hj : j < 8) (x : UInt8) : clearTop j (clearTop j x) = clearTop j x := by
  rw [clearTop_mask j hj, clearTop_mask j hj, UInt8.and_assoc, UInt8.and_self]

theorem clearTop_xor (j : Nat) (hj : j < 8) (x k : UInt8) :
    clearTop j (clearTop j (x ^^^ k) ^^^ k) = clearTop j x := by
  simp only [clearTop_mask j hj, and_xor_distrib, UInt8.and_assoc, UInt8.and_self]
  rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]

theorem clearTop_01 : ∀ j < 8, clearTop j 0 = 0 ∧ clearTop j 1 = 1 := by decide +kernel

theorem xorOctets_length (a b : Octets) : (xorOctets a b).length = min a.length b.length := by
  simp [xorOctets]

theorem clearLeftmost_length (j : Nat) (l : Octets) : (clearLeftmost j l).length = l.length := by
  cases l <;> rfl

theorem xor_cancel : ∀ (a m : Octets), a.length ≤ m.length → xorOctets (xorOctets a m) m = a
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: a, k :: m, h => by
    simp only [xorOctets, List.zipWith_cons_cons] at *
    rw [UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero]
    congr 1
    exact xor_cancel a m (by simp at h; omega)

theorem mask_round (j : Nat) (hj : j < 8) (D mask : Octets) (hl : D.length ≤ mask.length) :
    clearLeftmost j (xorOctets (clearLeftmost j (xorOctets D mask)) mask) = clearLeftmost j D := by
  match D, mask, hl with
  | [], _, _ => rfl
  | _ :: _, [], h => simp at h
  | d :: D, k :: m, h =>
    simp only [xorOctets, List.zipWith_cons_cons, clearLeftmost] at *
    rw [clearTop_xor j hj]
    congr 1
    exact xor_cancel D m (by simp at h; omega)

theorem sum_replicate (q k : Nat) : (List.replicate q k).sum = q * k := by
  induction q with
  | zero => simp
  | succ q ih => rw [List.replicate_succ, List.sum_cons, ih, Nat.succ_mul, Nat.add_comm]

theorem MGF1_length (h : HashAlg) (seed : Octets) (len : Nat) : (MGF1 h seed len).length = len := by
  unfold MGF1
  rw [List.length_take]
  have hp : 0 < h.hLen := by cases h <;> decide
  rw [List.length_flatMap]
  simp only [hash_length, List.map_const', List.length_range, sum_replicate]
  have h1 := Nat.div_add_mod (len + h.hLen - 1) h.hLen
  have h2 := Nat.mod_lt (len + h.hLen - 1) hp
  generalize (len + h.hLen - 1) / h.hLen = q at *
  rw [Nat.mul_comm] at h1
  generalize q * h.hLen = P at *
  omega

theorem em_split (E : Octets) (a hLen : Nat) (hl : E.length = a + hLen + 1)
    (hb : E.getLast? = some 0xbc) : E.take a ++ (E.drop a).take hLen ++ [0xbc] = E := by
  rw [← List.take_add]
  have hd : E.drop (a + hLen) = [0xbc] := by
    rw [List.getLast?_eq_getElem?, hl, Nat.add_sub_cancel] at hb
    rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
    rw [List.getElem?_eq_getElem (by omega), Option.some.injEq] at hb
    rw [hb]
  conv => rhs; rw [← List.take_append_drop (a + hLen) E]
  rw [hd]

theorem db_split (DB : Octets) (psLen sLen : Nat) (hl : DB.length = psLen + 1 + sLen)
    (h0 : DB.take psLen = List.replicate psLen 0) (h1 : DB.getD psLen 0 = 1) :
    List.replicate psLen 0 ++ [0x01] ++ DB.drop (DB.length - sLen) = DB := by
  rw [← h0, hl, show psLen + 1 + sLen - sLen = psLen + 1 by omega]
  conv => rhs; rw [← List.take_append_drop psLen DB]
  rw [List.drop_eq_getElem_cons (show psLen < DB.length by omega), List.append_assoc]
  congr 2
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at h1
  simp only [Option.getD_some] at h1
  rw [h1]; rfl

theorem clearLeftmost_db (j : Nat) (hj : j < 8) (psLen : Nat) (salt : Octets) :
    clearLeftmost j (List.replicate psLen 0 ++ [0x01] ++ salt) = List.replicate psLen 0 ++ [0x01] ++ salt := by
  cases psLen with
  | zero => simp [clearLeftmost, (clearTop_01 j hj).2]
  | succ n => simp [List.replicate_succ, clearLeftmost, (clearTop_01 j hj).1]

theorem clearLeftmost_idem (j : Nat) (hj : j < 8) (l : Octets) :
    clearLeftmost j (clearLeftmost j l) = clearLeftmost j l := by
  cases l with
  | nil => rfl
  | cons x r => simp [clearLeftmost, clearTop_idem j hj]

theorem emsaPssVerify_iff (h : HashAlg) (sLen : Nat) (M EM : Octets) (emBits : Nat) :
    emsaPssVerify h sLen M EM emBits = true ↔
      ∃ salt : Octets, salt.length = sLen ∧ emsaPssEncode h M emBits salt = some EM := by
  constructor
  · intro hv
    unfold emsaPssVerify at hv
    simp only at hv
    split at hv; · cases hv
    rename_i hlen
    split at hv; · cases hv
    rename_i h3
    split at hv; · cases hv
    rename_i h4
    split at hv; · cases hv
    rename_i h6
    split at hv; · cases hv
    rename_i h10
    simp only [ne_eq, Decidable.not_not, not_or, decide_eq_true_eq] at hlen h4 h6 h10 hv
    have hj : 8 * EM.length - emBits < 8 := by omega
    generalize hjd : 8 * EM.length - emBits = j at *
    generalize ha : EM.length - h.hLen - 1 = a at *
    generalize hH : List.take h.hLen (List.drop a EM) = H at *
    generalize hm : List.take a EM = maskedDB at *
    generalize hD : clearLeftmost j (xorOctets maskedDB (MGF1 h H a)) = DB at *
    have hml : maskedDB.length = a := by rw [← hm, List.length_take]; omega
    have hDl : DB.length = a := by
      rw [← hD, clearLeftmost_length, xorOctets_length, MGF1_length, hml]; simp
    refine ⟨DB.drop (DB.length - sLen), by simp; omega, ?_⟩
    unfold emsaPssEncode
    simp only [List.length_drop, show DB.length - (DB.length - sLen) = sLen by omega, ← hlen]
    rw [if_neg (by omega), ← hv]
    rw [show EM.length - sLen - h.hLen - 2 = EM.length - h.hLen - sLen - 2 by omega, ha,
      db_split DB _ sLen (by omega) h10.1 h10.2, ← hD, hjd, mask_round j hj _ _ (by rw [MGF1_length]; omega),
      h6, ← hm, ← hH]
    have := em_split EM a h.hLen (by omega) h4
    rw [this]
  · rintro ⟨salt, hs, he⟩
    unfold emsaPssEncode at he
    simp only at he
    split at he; · cases he
    rename_i hg
    simp only [Option.some.injEq] at he
    subst he
    rw [hs] at hg ⊢
    have hj : 8 * ((emBits + 7) / 8) - emBits < 8 := by omega
    generalize hjd : 8 * ((emBits + 7) / 8) - emBits = j at *
    generalize hL : (emBits + 7) / 8 = L at *
    generalize hH : h.hash (List.replicate 8 0 ++ h.hash M ++ salt) = H
    have hHl : H.length = h.hLen := by rw [← hH, hash_length]
    have hDl : (List.replicate (L - sLen - h.hLen - 2) 0 ++ [0x01] ++ salt).length = L - h.hLen - 1 := by
      simp; omega
    generalize hD : List.replicate (L - sLen - h.hLen - 2) 0 ++ [0x01] ++ salt = DB at *
    have hDj : clearLeftmost j DB = DB := by rw [← hD, clearLeftmost_db j hj]
    generalize hk : MGF1 h H (L - h.hLen - 1) = mask
    have hkl : mask.length = L - h.hLen - 1 := by rw [← hk, MGF1_length]
    generalize hm : clearLeftmost j (xorOctets DB mask) = mdb
    have hml : mdb.length = L - h.hLen - 1 := by
      rw [← hm, clearLeftmost_length, xorOctets_length, hDl, hkl]; simp
    have hEl : (mdb ++ H ++ [0xbc]).length = L := by simp [hml, hHl]; omega
    have ht : (mdb ++ H ++ [0xbc]).take (L - h.hLen - 1) = mdb := by
      rw [List.append_assoc, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
    have hd : ((mdb ++ H ++ [0xbc]).drop (L - h.hLen - 1)).take h.hLen = H := by
      rw [List.append_assoc, List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega)]
      simp [hml, hHl]
    have hmj : clearLeftmost j mdb = mdb := by rw [← hm, clearLeftmost_idem j hj]
    have hDB : clearLeftmost j (xorOctets mdb mask) = DB := by
      rw [← hm, mask_round j hj _ _ (by omega), hDj]
    have hps : L - h.hLen - sLen - 2 = L - sLen - h.hLen - 2 := by omega
    have h10a : DB.take (L - sLen - h.hLen - 2) = List.replicate (L - sLen - h.hLen - 2) 0 := by
      rw [← hD, List.append_assoc, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    have h10b : DB.getD (L - sLen - h.hLen - 2) 0 = 1 := by
      rw [← hD]; simp [List.getD_eq_getElem?_getD, List.getElem?_append_right]
    have hsalt : DB.drop (DB.length - sLen) = salt := by
      have e : L - h.hLen - 1 - sLen = (List.replicate (L - sLen - h.hLen - 2) (0 : UInt8) ++ [0x01]).length := by
        simp; omega
      rw [hDl, ← hD, e, List.drop_left]
    unfold emsaPssVerify
    simp only [hEl, hL, hjd, ht, hd, hmj, hk, hDB, hps, h10a, h10b, hsalt, hH]
    simp
    omega

/-! ## The code's EMSA-PSS-VERIFY is §9.1.2's -/

theorem toL_set0 (D : ByteArray) (v : UInt8) : toL (D.set! 0 v) = (toL D).set 0 v := by
  cases D; simp [toL, ByteArray.set!]

theorem toL_xorWith (a b : ByteArray) (h : a.size ≤ b.size) :
    toL (xorWith a b) = xorOctets (toL a) (toL b) := by
  apply List.ext_getElem
  · simp [toL_length, xorOctets_length]; omega
  · intro i h1 h2
    have hi : i < a.size := by rw [toL_length, xorWith_size] at h1; exact h1
    have e := byteAt_xorWith a b i hi
    simp only [byteAt_toL, List.getD_eq_getElem?_getD] at e
    rw [List.getElem?_eq_getElem h1] at e
    simp only [Option.getD_some] at e
    rw [e]
    simp only [xorOctets, List.getElem_zipWith]
    rw [List.getElem?_eq_getElem (by rw [toL_length]; omega),
      List.getElem?_eq_getElem (by rw [toL_length]; omega)]
    rfl

theorem toL_foldl_append (f : Nat → ByteArray) : ∀ (l : List Nat) (acc : ByteArray),
    toL (l.foldl (fun acc c => acc ++ f c) acc) = toL acc ++ l.flatMap (fun c => toL (f c)) := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons c l ih => intro acc; simp [ih, toL_append]

/-- The code's MGF1 is §B.2.1's. -/
theorem mgf1_eq (h : RSA.Hash) (seed : ByteArray) (len : Nat) :
    toL (RSA.mgf1 h seed len) = MGF1 (hashAlg h) (toL seed) len := by
  unfold RSA.mgf1 MGF1
  simp only
  rw [toL_extract, toL_foldl_append, hLen_eq]
  have e : (fun c => toL (h.digest (seed ++ beN 4 c))) =
      (fun c => (hashAlg h).hash (toL seed ++ digits 4 c)) := by
    funext c; rw [digest_eq, toL_append, toL_beN]
  rw [e]
  simp [toL]

theorem mgf1_size (h : RSA.Hash) (seed : ByteArray) (len : Nat) : (RSA.mgf1 h seed len).size = len := by
  rw [← toL_length, mgf1_eq, MGF1_length]

theorem ctEq_eq (a b : ByteArray) : ctEq a b = decide (toL a = toL b) := by
  by_cases e : a = b
  · subst e; simp [ctEq_self]
  · have : toL a ≠ toL b := fun h => e (toL_inj a b h)
    simp only [this, decide_false]
    cases hc : ctEq a b
    · rfl
    · exact absurd ((ctEq_iff a b).mp hc) e

theorem top_nat : ∀ n < 256, ∀ j < 8,
    (decide (j > 0) && (n.toUInt8 &&& ~~~((0xff : UInt8) >>> j.toUInt8)) != 0) =
      decide (clearTop j n.toUInt8 ≠ n.toUInt8) := by decide +kernel

theorem top_eq (j : Nat) (hj : j < 8) (x : UInt8) :
    (decide (j > 0) && (x &&& ~~~((0xff : UInt8) >>> j.toUInt8)) != 0) = decide (clearTop j x ≠ x) := by
  have := top_nat x.toNat x.toNat_lt j hj
  simpa using this

theorem take_rep (D : Octets) (n : Nat) (hn : n ≤ D.length) :
    D.take n = List.replicate n 0 ↔ ∀ i < n, D.getD i 0 = 0 := by
  constructor
  · intro h i hi
    have := congrArg (fun l => l.getD i 0) h
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, if_true,
      List.getElem?_replicate] at this
    simpa [List.getD_eq_getElem?_getD] using this
  · intro h
    apply List.ext_getElem (by simp; omega)
    intro i h1 h2
    simp only [List.length_take] at h1
    have := h i (by omega)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)] at this
    simpa using this

theorem ps_any (D : Octets) (n : Nat) (hn : n < D.length) :
    ((List.range n).any (fun i => D.getD i 0 != 0) || D.getD n 0 != 1) =
      decide (D.take n ≠ List.replicate n 0 ∨ D.getD n 0 ≠ 1) := by
  have e : (List.range n).any (fun i => D.getD i 0 != 0) = decide (D.take n ≠ List.replicate n 0) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_iff, ne_eq, take_rep D n (by omega)]
    simp only [List.mem_range, bne_iff_ne, ne_eq]
    constructor
    · rintro ⟨i, hi, hne⟩ hall; exact hne (hall i hi)
    · intro h
      exact Classical.byContradiction fun hc =>
        h (fun i hi => Classical.byContradiction fun hne => hc ⟨i, hi, hne⟩)
  rw [e]
  generalize D.getD n 0 = x
  by_cases a : D.take n = List.replicate n 0 <;> by_cases b : x = 1 <;> simp [a, b]

theorem set_clear (j : Nat) (hj : j < 8) (L : Octets) :
    L.set 0 (L.getD 0 0 &&& ((0xff : UInt8) >>> j.toUInt8)) = clearLeftmost j L := by
  cases L with
  | nil => rfl
  | cons x r => simp [clearLeftmost, clearTop_mask j hj]

theorem top_list (j : Nat) (hj : j < 8) (L : Octets) (hL : L ≠ []) :
    (decide (j > 0) && (L.getD 0 0 &&& ~~~((0xff : UInt8) >>> j.toUInt8)) != 0) =
      decide (clearLeftmost j L ≠ L) := by
  cases L with
  | nil => exact absurd rfl hL
  | cons x r =>
    rw [List.getD_cons_zero, top_eq j hj]
    simp [clearLeftmost]

theorem emsaPssVerify_eq (h : RSA.Hash) (sLen emBits : Nat) (msg em : ByteArray)
    (hlen : em.size = (emBits + 7) / 8) :
    RSA.emsaPssVerify h sLen emBits msg em = emsaPssVerify (hashAlg h) sLen (toL msg) (toL em) emBits := by
  have hx : (RSA.mgf1 h (em.extract (em.size - h.len - 1) (em.size - 1)) (em.size - h.len - 1)).size ≥
      (em.extract 0 (em.size - h.len - 1)).size := by
    rw [mgf1_size, ByteArray.size_extract]; omega
  unfold RSA.emsaPssVerify emsaPssVerify
  simp only [byteAt_toL, toL_set0, toL_xorWith _ _ hx, ctEq_eq, digest_eq, toL_append, toL_extract,
    toL_zeros, mgf1_eq, toL_length, hLen_eq, ByteArray.size_set!, xorWith_size, ByteArray.size_extract]
  rw [if_neg (show ¬ (em.size ≠ (emBits + 7) / 8) by omega)]
  by_cases h3 : em.size < h.len + sLen + 2
  · simp [h3]
  rw [if_neg h3, if_neg h3]
  have hj : 8 * em.size - emBits < 8 := by omega
  have e1 : em.size - 1 - (em.size - h.len - 1) = h.len := by omega
  have e2 : min (em.size - h.len - 1) em.size = em.size - h.len - 1 := by omega
  simp only [List.drop_zero, Nat.sub_zero, e1, e2, set_clear _ hj]
  have hE : (toL em).length = em.size := toL_length em
  generalize 8 * em.size - emBits = j at *
  generalize toL em = E at *
  rw [← hE] at h3 e1 e2 ⊢
  have hlast : ((E.getD (E.length - 1) 0 != 188) = true) = (E.getLast? ≠ some 188) := by
    rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
    simp
  simp only [hlast]
  have hne : E.take (E.length - h.len - 1) ≠ [] := by
    rw [ne_eq, List.take_eq_nil_iff, not_or]
    refine ⟨by omega, fun hc => ?_⟩
    rw [hc] at h3; simp at h3
  rw [top_list j hj _ hne]
  generalize hD : clearLeftmost j (xorOctets (E.take (E.length - h.len - 1))
    (MGF1 (hashAlg h) ((E.drop (E.length - h.len - 1)).take h.len) (E.length - h.len - 1))) = D
  have hDl : D.length = E.length - h.len - 1 := by
    rw [← hD, clearLeftmost_length, xorOctets_length, MGF1_length]; simp; omega
  rw [ps_any D _ (by omega)]
  have hs : List.take (E.length - h.len - 1 - (E.length - h.len - 1 - sLen))
      (List.drop (E.length - h.len - 1 - sLen) D) = D.drop (D.length - sLen) := by
    rw [hDl, List.take_of_length_le (by simp; omega)]
  rw [hs]
  simp

/-- **RSASSA-PSS verification is RFC 8017 §8.1.2 / §9.1**: `verifyPssSalt` accepts exactly the
signatures `S` of `k` octets with `S < n` whose `S^e mod n`, as `emLen` octets, is the EMSA-PSS
encoding of the message with some salt of `sLen` octets — for every key, hash, salt length,
message and signature. -/
theorem verifyPssSalt_iff (pk : RSA.PublicKey) (h : RSA.Hash) (sLen : Nat) (msg sig : ByteArray) :
    RSA.verifyPssSalt pk h sLen msg sig = true ↔
      PssValid pk.n pk.e (hashAlg h) sLen (toL msg) (toL sig) := by
  unfold RSA.verifyPssSalt PssValid
  rw [vp1_eq]
  have hb : modBits pk.n - 1 = Nat.log2 pk.n + 1 - 1 := rfl
  by_cases hl : (toL sig).length = octLen pk.n
  · rw [if_pos hl]
    simp only [hl, true_and]
    unfold RSAVP1
    by_cases hs : OS2IP (toL sig) < pk.n
    · rw [if_pos hs]
      simp only [Option.some.injEq, exists_eq_left', ← hb]
      generalize OS2IP (toL sig) ^ pk.e % pk.n = m
      generalize modBits pk.n - 1 = emBits
      have e256 : 2 ^ (8 * ((emBits + 7) / 8)) = 256 ^ ((emBits + 7) / 8) := by
        rw [Nat.pow_mul]
      by_cases hm : m ≥ 2 ^ (8 * ((emBits + 7) / 8))
      · rw [if_pos hm]
        constructor
        · intro hc; cases hc
        · rintro ⟨m', EM, salt, rfl, hI, -, -⟩
          simp only [PKCS1.I2OSP] at hI
          rw [if_pos (by omega)] at hI
          cases hI
      · rw [if_neg hm, emsaPssVerify_eq _ _ _ _ _ (by rw [beN_size]), toL_beN, emsaPssVerify_iff]
        have hI := digits_lt ((emBits + 7) / 8) m (by omega)
        constructor
        · rintro ⟨salt, hs, he⟩
          exact ⟨m, _, salt, rfl, hI, hs, he⟩
        · rintro ⟨m', EM, salt, rfl, hI', hs, he⟩
          rw [hI, Option.some.injEq] at hI'
          exact ⟨salt, hs, hI' ▸ he⟩
    · rw [if_neg hs]; simp
  · rw [if_neg hl]; simp [hl]

/-- TLS 1.3's RSA-PSS (salt length = hash length, RFC 8446 §4.2.3). -/
theorem verifyPss_iff (pk : RSA.PublicKey) (h : RSA.Hash) (msg sig : ByteArray) :
    RSA.verifyPss pk h msg sig = true ↔
      PssValid pk.n pk.e (hashAlg h) (hashAlg h).hLen (toL msg) (toL sig) := by
  rw [hLen_eq]; exact verifyPssSalt_iff pk h h.len msg sig

end LeanTLS.Spec.RSAProps
