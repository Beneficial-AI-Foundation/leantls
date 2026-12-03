import CODE.LeanTLS.SHA512
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.Bytes
/-!
# Lemmas about `LeanTLS.SHA512`

Proofs moved out of `CODE/LeanTLS/SHA512.lean`: the code module keeps only the implementation.
-/

namespace LeanTLS.SHA512

theorem pad_size_mod (m : ByteArray) : (pad m).size % 128 = 0 := by
  simp [pad, ByteArray.size_append]; unfold padZeros; omega

@[simp] theorem digestBytes_size (n : Nat) (h : Array UInt64) : (digestBytes n h).size = n :=
  Array.size_ofFn

@[simp] theorem hash512_size (m : ByteArray) : (hash512 m).size = 64 := digestBytes_size _ _

@[simp] theorem hash384_size (m : ByteArray) : (hash384 m).size = 48 := digestBytes_size _ _

end LeanTLS.SHA512

