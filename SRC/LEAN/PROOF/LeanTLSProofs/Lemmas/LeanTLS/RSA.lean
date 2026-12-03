import CODE.LeanTLS.RSA
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.SHA256
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.SHA512
/-!
# Lemmas about `LeanTLS.RSA`

Proofs moved out of `CODE/LeanTLS/RSA.lean`: the code module keeps only the implementation.
-/

namespace LeanTLS.RSA

theorem Hash.digest_size (h : Hash) (m : ByteArray) : (h.digest m).size = h.len := by
  cases h <;> simp [Hash.digest, Hash.len]

end LeanTLS.RSA

