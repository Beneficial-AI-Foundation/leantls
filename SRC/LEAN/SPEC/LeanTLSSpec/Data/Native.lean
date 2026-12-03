import CODE.LeanTLS.HKDF
import CODE.LeanTLS.AEAD
/-!
# Data for the known-answer checks: Native

Inputs of the multi-block known-answer checks (HMAC with a long key, HKDF, the RFC 8439 AEAD).
The checks are in `PROOF/LeanTLSProofs/Vectors/Native.lean`, now with `decide +kernel` (the file
keeps its old name).
-/
namespace LeanTLS.Spec
open LeanTLS

def rfc8439Key := ofHex "808182838485868788898a8b8c8d8e8f909192939495969798999a9b9c9d9e9f"
def rfc8439Nonce := ofHex "070000004041424344454647"
def rfc8439Aad := ofHex "50515253c0c1c2c3c4c5c6c7"
def rfc8439Pt := ofString ("Ladies and Gentlemen of the class of '99: If I could offer you " ++
  "only one tip for the future, sunscreen would be it.")

end LeanTLS.Spec
