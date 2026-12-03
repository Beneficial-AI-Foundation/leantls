import CODE.LeanTLS.ASN1
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.Bytes
/-!
# Lemmas about `LeanTLS.ASN1`

Proofs moved out of `CODE/LeanTLS/ASN1.lean`: the code module keeps only the implementation.
-/

namespace LeanTLS.ASN1

theorem readLen_gt (b : ByteArray) (i len s : Nat) (h : readLen b i = some (len, s)) : i < s := by
  unfold readLen at h
  dsimp only at h
  split at h
  · split at h
    · simp at h; omega
    · split at h
      · contradiction
      · simp at h; omega
  · contradiction

/-- **Bounds**: a parsed element starts at `i`, its content follows its header, and it ends
    inside the buffer. -/
theorem tlv_bounds (b : ByteArray) (i : Nat) (t : TLV) (h : tlv b i = some t) :
    t.hdr = i ∧ i < t.start ∧ t.start ≤ t.stop ∧ t.stop ≤ b.size := by
  unfold tlv at h
  dsimp only at h
  split at h
  · split at h
    · contradiction
    · split at h
      · contradiction
      · next len s hl =>
        split at h
        · simp at h; subst h
          have := readLen_gt b (i + 1) len s hl
          refine ⟨rfl, ?_, ?_, ?_⟩ <;> dsimp only <;> omega
        · contradiction
  · contradiction

end LeanTLS.ASN1

