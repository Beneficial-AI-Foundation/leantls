import CODE.LeanTLS.HKDF
import CODE.LeanTLS.AEAD
import CODE.LeanTLS.X25519
/-!
# Data for the known-answer checks: Kernel

Inputs of the RFC known-answer checks for SHA-256, HMAC, ChaCha20, Poly1305 and X25519. The
checks are in `PROOF/LeanTLSProofs/Vectors/Kernel.lean` (`decide +kernel`) and are part of the
specs in `SPECS_FOR_HUMANS/Correctness/KnownAnswers.lean`.
-/
namespace LeanTLS.Spec
open LeanTLS

/-! ## X25519 (RFC 7748) -/

def aliceSk := ofHex "77076d0a7318a57d3c16c17251b26645df4c2f87ebc0992ab177fba51db92c2a"
def bobSk   := ofHex "5dab087e624a8a4b79e17f8b83800ee66f3bb1292618b6fd1c2f8b27ff88e0eb"

end LeanTLS.Spec
