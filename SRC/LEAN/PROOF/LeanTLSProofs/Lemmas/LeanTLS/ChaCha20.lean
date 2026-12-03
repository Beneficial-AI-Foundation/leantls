import CODE.LeanTLS.ChaCha20
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.Bytes
/-!
# Lemmas about `LeanTLS.ChaCha20`

Proofs moved out of `CODE/LeanTLS/ChaCha20.lean`: the code module keeps only the implementation.
-/

namespace LeanTLS.ChaCha20

@[simp] theorem block_size (k : ByteArray) (c : UInt32) (n : ByteArray) : (block k c n).size = 64 :=
  Array.size_ofFn

@[simp] theorem encrypt_size (k : ByteArray) (c : UInt32) (n m : ByteArray) :
    (encrypt k c n m).size = m.size := xorWith_size _ _

/-- ChaCha20 decryption inverts encryption, for every key, counter, nonce and message. -/
theorem encrypt_encrypt (k : ByteArray) (c : UInt32) (n m : ByteArray) :
    encrypt k c n (encrypt k c n m) = m := by
  unfold encrypt
  rw [xorWith_size]
  exact xorWith_xorWith _ _

end LeanTLS.ChaCha20

