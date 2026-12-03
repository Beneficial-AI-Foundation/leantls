import CODE.LeanTLS
import CODE.LeanBrowse
/-!
# Security: Encryption

Encrypted data cannot be changed in transit without the change being noticed.
-/

namespace LeanTLSSpec

open LeanTLS LeanTLS.AEAD in
/--PRIMARY SPEC
Whenever decryption accepts a message, the message was at least 16 bytes long and its last 16 bytes
(the authentication tag) matched the tag computed from the rest of the message with the same key,
nonce and associated data. A message whose tag does not match is never accepted.
-/
def openMsg_some_tag : Prop :=
  ∀ (k n a c m : ByteArray) (h : openMsg k n a c = some m),
    16 ≤ c.size ∧
    ctEq (c.extract (c.size - 16) c.size) (tag k n a (c.extract 0 (c.size - 16))) = true

end LeanTLSSpec
