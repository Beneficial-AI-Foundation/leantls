import CODE.LeanTLS
import CODE.LeanBrowse
/-!
# Correctness: Encryption

Encryption and decryption undo each other, and the fast message-authentication code computes exactly
the standard one.
-/

namespace LeanTLSSpec

open LeanTLS LeanTLS.Poly1305 in
/--PRIMARY SPEC
The fast Poly1305 message-authentication code that the program actually runs gives exactly the same
result as the textbook definition from RFC 8439, for every key and message.
-/
def macFast_eq : Prop :=
  ∀ (key msg : ByteArray),
    macFast key msg = mac key msg

end LeanTLSSpec
