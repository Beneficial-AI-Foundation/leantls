import CODE.LeanTLS.X25519
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.Bytes
/-!
# Lemmas about `LeanTLS.X25519`

Proofs moved out of `CODE/LeanTLS/X25519.lean`: the code module keeps only the implementation.
-/

namespace LeanTLS.X25519

theorem clamp_mul8 (n : Nat) : clamp n % 8 = 0 := by
  unfold clamp; omega

theorem clamp_range (n : Nat) : 2 ^ 254 ≤ clamp n ∧ clamp n < 2 ^ 255 := by
  unfold clamp
  have h := Nat.mod_lt n (show 2 ^ 254 > 0 by decide)
  constructor <;> omega

@[simp] theorem x25519_size (k u : ByteArray) : (x25519 k u).size = 32 := leN_size _ _

/-- The ladder's output is always a reduced field element. -/
theorem ladder_lt (k u : Nat) : ladder k u < p := by
  unfold ladder fmul
  exact Nat.mod_lt _ (by decide)

end LeanTLS.X25519

