import CODE.LeanTLS
import CODE.LeanBrowse
/-!
# Secondary specs: Encryption

Specs that the proof of another spec uses (see `SPEC/DEPENDENCIES.md`). They are proved and checked
like the others, but are not listed on their own in `specs.csv`.
-/

namespace LeanTLSSpec

open LeanTLS LeanTLS.AEAD in
/--SECONDARY SPEC
Decrypting an encrypted message with the same key, nonce and associated data gives back exactly the
original message (ChaCha20-Poly1305, RFC 8439).
-/
def openMsg_sealMsg : Prop :=
  ∀ (k n a m : ByteArray),
    openMsg k n a (sealMsg k n a m) = some m

open LeanTLS LeanTLS.AEAD in
/--SECONDARY SPEC
An encrypted message is exactly 16 bytes longer than the original: the 16-byte authentication tag.
-/
def sealMsg_size : Prop :=
  ∀ (k n a m : ByteArray),
    (sealMsg k n a m).size = m.size + 16

open LeanTLS LeanTLS.ChaCha20 in
/--SECONDARY SPEC
ChaCha20 encryption applied twice with the same key, counter and nonce gives back the original data,
so the same function decrypts.
-/
def encrypt_encrypt : Prop :=
  ∀ (k : ByteArray) (c : UInt32) (n m : ByteArray),
    encrypt k c n (encrypt k c n m) = m

end LeanTLSSpec
