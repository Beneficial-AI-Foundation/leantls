import CODE.LeanTLS.SHA256
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.Bytes
/-!
# Lemmas about `LeanTLS.SHA256`

Proofs moved out of `CODE/LeanTLS/SHA256.lean`: the code module keeps only the implementation.
-/

namespace LeanTLS.SHA256

theorem pad_size (m : ByteArray) : (pad m).size = m.size + 1 + padZeros m.size + 8 := by
  simp [pad, ByteArray.size_append]

/-- Padding always yields whole 64-byte blocks. -/
theorem pad_size_mod (m : ByteArray) : (pad m).size % 64 = 0 := by
  rw [pad_size]; unfold padZeros; omega

/-- Padding keeps the message as a prefix. -/
theorem pad_prefix (m : ByteArray) : (pad m).extract 0 m.size = m := by
  simp [pad, ByteArray.append_assoc, ByteArray.extract_append_eq_left]

/-- SHA-256 output is always 32 bytes. -/
@[simp] theorem digestBytes_size (h : Array UInt32) : (digestBytes h).size = 32 :=
  Array.size_ofFn

@[simp] theorem hash_size (m : ByteArray) : (hash m).size = 32 := digestBytes_size _

end LeanTLS.SHA256

