import CODE.LeanTLS.AEAD
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.ChaCha20
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.Poly1305
/-!
# Lemmas about `LeanTLS.AEAD`

Proofs moved out of `CODE/LeanTLS/AEAD.lean`: the code module keeps only the implementation.
-/

namespace LeanTLS
namespace AEAD

@[simp] theorem tag_size (k n a c : ByteArray) : (tag k n a c).size = 16 := Poly1305.mac_size _ _

theorem sealMsg_size (k n a m : ByteArray) : (sealMsg k n a m).size = m.size + 16 := by
  simp [sealMsg, ByteArray.size_append]

/-- **Correctness**: opening a sealed message with the same key/nonce/AAD returns it. -/
theorem openMsg_sealMsg (k n a m : ByteArray) : openMsg k n a (sealMsg k n a m) = some m := by
  have hs := sealMsg_size k n a m
  have hct : (sealMsg k n a m).extract 0 (m.size) = ChaCha20.encrypt k 1 n m := by
    simp only [sealMsg]
    exact ByteArray.extract_append_eq_left (by simp)
  have htag : (sealMsg k n a m).extract m.size (m.size + 16) =
      tag k n a (ChaCha20.encrypt k 1 n m) := by
    simp only [sealMsg]
    exact ByteArray.extract_append_eq_right (by simp) (by simp)
  unfold openMsg
  rw [hs, ite_eq_right (by omega), Nat.add_sub_cancel, hct, htag]
  simp [ctEq_self, ChaCha20.encrypt_encrypt]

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

end AEAD

end LeanTLS

