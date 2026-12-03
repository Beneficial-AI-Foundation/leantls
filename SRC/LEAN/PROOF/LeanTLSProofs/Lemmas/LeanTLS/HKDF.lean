import CODE.LeanTLS.HKDF
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.SHA256
/-!
# Lemmas about `LeanTLS.HKDF`

Proofs moved out of `CODE/LeanTLS/HKDF.lean`: the code module keeps only the implementation.
-/

namespace LeanTLS

@[simp] theorem hmac_size (key msg : ByteArray) : (hmac key msg).size = 32 := by
  simp [hmac]

namespace HKDF

theorem blocks_size (prk info : ByteArray) (n i : Nat) (prev acc : ByteArray) :
    (blocks prk info n i prev acc).size = acc.size + 32 * n := by
  induction n generalizing i prev acc with
  | zero => simp [blocks]
  | succ n ih => simp [blocks, ih, ByteArray.size_append]; omega

/-- HKDF-Expand returns exactly the requested number of bytes. -/
@[simp] theorem expand_size (prk info : ByteArray) (len : Nat) : (expand prk info len).size = len := by
  simp [expand, blocks_size, ByteArray.size_extract]; omega

end HKDF

end LeanTLS

