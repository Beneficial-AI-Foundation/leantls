import CODE.LeanTLS.Poly1305
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.Bytes
/-!
# Lemmas about `LeanTLS.Poly1305`

Proofs moved out of `CODE/LeanTLS/Poly1305.lean`: the code module keeps only the implementation.
-/

namespace LeanTLS.Poly1305

@[simp] theorem mac_size (k m : ByteArray) : (mac k m).size = 16 := leN_size _ _

end LeanTLS.Poly1305

