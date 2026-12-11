import LeanTLS.ChaCha20
import LeanTLS.Poly1305
import LeanTLS.GCM
/-!
# The record layer's AEAD: ChaCha20-Poly1305 (RFC 8439 §2.8) and AES-128-GCM (SP 800-38D)

Both TLS 1.3 suites LeanTLS implements are "stream cipher + 16-byte tag over the ciphertext":
* TLS_CHACHA20_POLY1305_SHA256: ChaCha20 from block counter 1, Poly1305 tag with the one-time key
  from block 0 (`chachaTag`);
* TLS_AES_128_GCM_SHA256: GCTR from `inc32(J0)`, GHASH tag (`GCM.tag`).

The AEAD is selected by the length of the key: the key schedule derives a 16-byte key for
TLS_AES_128_GCM_SHA256 and a 32-byte key for TLS_CHACHA20_POLY1305_SHA256 (`TLS13.suiteKeyLen`,
`trafficKeys`); `sealMsg`/`openMsg` are AES-128-GCM exactly when the key has 16 bytes
(`sealMsg_gcm`, `openMsg_gcm`) and ChaCha20-Poly1305 otherwise (`sealMsg_chacha`). The round
trip (`openMsg_sealMsg`) and the tag check (`openMsg_some`) are proved once for both.
-/
namespace LeanTLS



namespace AEAD

def pad16 (b : ByteArray) : ByteArray := zeros ((16 - b.size % 16) % 16)

def macData (aad ct : ByteArray) : ByteArray :=
  aad ++ pad16 aad ++ ct ++ pad16 ct ++ leN 8 aad.size ++ leN 8 ct.size

/-- The ChaCha20-Poly1305 tag (RFC 8439 §2.8): Poly1305 under the one-time key (the first 32
    bytes of ChaCha20 block 0) over `macData`. -/
def chachaTag (key nonce aad ct : ByteArray) : ByteArray :=
  let otk := (ChaCha20.block key 0 nonce).extract 0 32
  Poly1305.mac otk (macData aad ct)

/-- Is this an AES-128-GCM key (16 bytes)? Otherwise the AEAD is ChaCha20-Poly1305. -/
def isGCM (key : ByteArray) : Prop := key.size = 16

instance (key : ByteArray) : Decidable (isGCM key) := inferInstanceAs (Decidable (key.size = 16))

/-- The AEAD's encryption of the payload (decryption is the same function): GCTR from
    `inc32(J0)` for AES-128-GCM, ChaCha20 from block counter 1 for ChaCha20-Poly1305. -/
def crypt (key nonce m : ByteArray) : ByteArray :=
  if isGCM key then GCM.gctr key (GCM.inc32 (GCM.j0 (GCM.hashKey key) nonce)) m
  else ChaCha20.encrypt key 1 nonce m

@[simp] theorem crypt_size (k n m : ByteArray) : (crypt k n m).size = m.size := by
  unfold crypt; split <;> simp

theorem crypt_crypt (k n m : ByteArray) : crypt k n (crypt k n m) = m := by
  unfold crypt
  split
  · exact GCM.gctr_gctr _ _ _
  · exact ChaCha20.encrypt_encrypt _ _ _ _

/-- The 16-byte tag over the additional data and the ciphertext. -/
def tag (key nonce aad ct : ByteArray) : ByteArray :=
  if isGCM key then GCM.tag key nonce aad ct else chachaTag key nonce aad ct

@[simp] theorem tag_size (k n a c : ByteArray) : (tag k n a c).size = 16 := by
  unfold tag chachaTag; split <;> simp

/-- Encrypt and authenticate: returns `ciphertext ‖ 16-byte tag`. -/
def sealMsg (key nonce aad pt : ByteArray) : ByteArray :=
  let ct := crypt key nonce pt
  ct ++ tag key nonce aad ct

theorem sealMsg_size (k n a m : ByteArray) : (sealMsg k n a m).size = m.size + 16 := by
  simp [sealMsg, ByteArray.size_append]

/-- Verify and decrypt. `none` iff the tag does not match (or input is shorter than a tag). -/
def openMsg (key nonce aad ctt : ByteArray) : Option ByteArray :=
  if ctt.size < 16 then none else
  let ct := ctt.extract 0 (ctt.size - 16)
  let t := ctt.extract (ctt.size - 16) ctt.size
  if ctEq t (tag key nonce aad ct) then some (crypt key nonce ct) else none

/-- **Correctness**: opening a sealed message with the same key/nonce/AAD returns it. -/
theorem openMsg_sealMsg (k n a m : ByteArray) : openMsg k n a (sealMsg k n a m) = some m := by
  have hs := sealMsg_size k n a m
  have hct : (sealMsg k n a m).extract 0 (m.size) = crypt k n m := by
    simp only [sealMsg]
    exact ByteArray.extract_append_eq_left (by simp)
  have htag : (sealMsg k n a m).extract m.size (m.size + 16) =
      tag k n a (crypt k n m) := by
    simp only [sealMsg]
    exact ByteArray.extract_append_eq_right (by simp) (by simp)
  unfold openMsg
  rw [hs, ite_eq_right (by omega), Nat.add_sub_cancel, hct, htag]
  simp [ctEq_self, crypt_crypt]

/-- **Integrity (structural)**: whatever `open` accepts, it accepted because the tag over the
    received ciphertext matched. -/
theorem openMsg_some_tag (k n a c m : ByteArray) (h : openMsg k n a c = some m) :
    16 ≤ c.size ∧
    ctEq (c.extract (c.size - 16) c.size) (tag k n a (c.extract 0 (c.size - 16))) = true := by
  unfold openMsg at h
  simp only [] at h
  split at h
  · contradiction
  · split at h
    · exact ⟨by omega, by assumption⟩
    · contradiction

/-- **Integrity (byte equality)**: `openMsg` returns `m` only if the last 16 bytes of the input
    are exactly the tag (GHASH-based for a 16-byte key, Poly1305 otherwise) of the rest, and `m`
    is the decryption of the rest.
    (From the independent review's `openMsg_some_tag'`; uses `ctEq_sound`.) -/
theorem openMsg_some (k n a c m : ByteArray) (h : openMsg k n a c = some m) :
    16 ≤ c.size ∧
    c.extract (c.size - 16) c.size = tag k n a (c.extract 0 (c.size - 16)) ∧
    m = crypt k n (c.extract 0 (c.size - 16)) := by
  have ⟨h1, h2⟩ := openMsg_some_tag k n a c m h
  refine ⟨h1, ctEq_sound _ _ h2, ?_⟩
  unfold openMsg at h
  simp only [show ¬ c.size < 16 by omega, ↓reduceIte, h2] at h
  exact (Option.some.inj h).symm

/-! ## Which AEAD runs, stated against the two standards -/

/-- **A 16-byte key seals with AES-128-GCM**: the output is GCM-AE's `C ‖ T` (SP 800-38D
    Algorithm 4, 128-bit tag) with the nonce as the 96-bit IV and the record header as `A`. -/
theorem sealMsg_gcm (k n a m : ByteArray) (hk : k.size = 16) :
    sealMsg k n a m = (GCM.encrypt k n a m).1 ++ (GCM.encrypt k n a m).2 := by
  simp [sealMsg, crypt, tag, isGCM, hk, GCM.encrypt]

/-- **A 16-byte key opens with AES-128-GCM**: `openMsg` splits off the last 16 bytes as the tag
    and is GCM-AD (SP 800-38D Algorithm 5): the plaintext exactly when the tag equals the one
    recomputed from the ciphertext and the additional data, `none` (FAIL) otherwise. -/
theorem openMsg_gcm (k n a c : ByteArray) (hk : k.size = 16) :
    openMsg k n a c = if c.size < 16 then none else
      GCM.decrypt k n a (c.extract 0 (c.size - 16)) (c.extract (c.size - 16) c.size) := by
  unfold openMsg GCM.decrypt
  simp only [crypt, tag, isGCM, hk, ↓reduceIte]
  split
  · rfl
  · by_cases h : c.extract (c.size - 16) c.size =
        GCM.tag k n a (c.extract 0 (c.size - 16))
    · rw [if_pos ((ctEq_iff _ _).mpr h), if_pos h]
    · rw [if_neg (fun e => h ((ctEq_iff _ _).mp e)), if_neg h]

/-- **Any other key seals with ChaCha20-Poly1305** (RFC 8439 §2.8): ChaCha20 from counter 1,
    then the Poly1305 tag. -/
theorem sealMsg_chacha (k n a m : ByteArray) (hk : k.size ≠ 16) :
    sealMsg k n a m = ChaCha20.encrypt k 1 n m ++ chachaTag k n a (ChaCha20.encrypt k 1 n m) := by
  simp [sealMsg, crypt, tag, isGCM, hk]

theorem openMsg_chacha (k n a c : ByteArray) (hk : k.size ≠ 16) :
    openMsg k n a c = if c.size < 16 then none else
      if ctEq (c.extract (c.size - 16) c.size) (chachaTag k n a (c.extract 0 (c.size - 16)))
      then some (ChaCha20.encrypt k 1 n (c.extract 0 (c.size - 16))) else none := by
  simp [openMsg, crypt, tag, isGCM, hk]

end AEAD
end LeanTLS
