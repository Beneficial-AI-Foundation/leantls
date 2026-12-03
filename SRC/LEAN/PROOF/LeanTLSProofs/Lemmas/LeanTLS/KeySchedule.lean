import CODE.LeanTLS.KeySchedule
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.HKDF
/-!
# Lemmas about `LeanTLS.KeySchedule`

Proofs moved out of `CODE/LeanTLS/KeySchedule.lean`: the code module keeps only the implementation.
-/

namespace LeanTLS.TLS13

@[simp] theorem expandLabel_size (s : ByteArray) (l : String) (c : ByteArray) (n : Nat) :
    (expandLabel s l c n).size = n := HKDF.expand_size _ _ _

@[simp] theorem finishedVerify_size (k t : ByteArray) : (finishedVerify k t).size = 32 :=
  hmac_size _ _

theorem trafficKeys_sizes (s : ByteArray) (n : Nat) :
    (trafficKeys s n).key.size = n ∧ (trafficKeys s n).iv.size = 12 := by
  simp [trafficKeys]

end LeanTLS.TLS13

