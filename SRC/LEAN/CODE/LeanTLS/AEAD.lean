import CODE.LeanTLS.ChaCha20
import CODE.LeanTLS.Poly1305
/-!
# Poly1305 and ChaCha20-Poly1305 AEAD (RFC 8439 §2.5–2.8)
-/
namespace LeanTLS



namespace AEAD

def pad16 (b : ByteArray) : ByteArray := zeros ((16 - b.size % 16) % 16)

def macData (aad ct : ByteArray) : ByteArray :=
  aad ++ pad16 aad ++ ct ++ pad16 ct ++ leN 8 aad.size ++ leN 8 ct.size

def tag (key nonce aad ct : ByteArray) : ByteArray :=
  let otk := (ChaCha20.block key 0 nonce).extract 0 32
  Poly1305.mac otk (macData aad ct)

/-- Encrypt and authenticate: returns `ciphertext ‖ 16-byte tag`. -/
def sealMsg (key nonce aad pt : ByteArray) : ByteArray :=
  let ct := ChaCha20.encrypt key 1 nonce pt
  ct ++ tag key nonce aad ct

/-- Verify and decrypt. `none` iff the tag does not match (or input is shorter than a tag). -/
def openMsg (key nonce aad ctt : ByteArray) : Option ByteArray :=
  if ctt.size < 16 then none else
  let ct := ctt.extract 0 (ctt.size - 16)
  let t := ctt.extract (ctt.size - 16) ctt.size
  if ctEq t (tag key nonce aad ct) then some (ChaCha20.encrypt key 1 nonce ct) else none

end AEAD
end LeanTLS
