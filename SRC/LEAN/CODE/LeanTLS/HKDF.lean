import CODE.LeanTLS.SHA256
/-!
# HMAC-SHA256 (RFC 2104) and HKDF (RFC 5869)
-/
namespace LeanTLS

def hmac (key msg : ByteArray) : ByteArray :=
  let k := if key.size > 64 then SHA256.hash key else key
  let k := k ++ zeros (64 - k.size)
  SHA256.hash (mapBytes (· ^^^ 0x5c) k ++ SHA256.hash (mapBytes (· ^^^ 0x36) k ++ msg))

namespace HKDF

def extract (salt ikm : ByteArray) : ByteArray := hmac salt ikm

/-- Produce `n` more blocks `T(i)`, appending to `acc`. -/
def blocks (prk info : ByteArray) : Nat → Nat → ByteArray → ByteArray → ByteArray
  | 0, _, _, acc => acc
  | n + 1, i, prev, acc =>
    let t := hmac prk (prev ++ info ++ u8 i)
    blocks prk info n (i + 1) t (acc ++ t)

def expand (prk info : ByteArray) (len : Nat) : ByteArray :=
  (blocks prk info ((len + 31) / 32) 1 ByteArray.empty ByteArray.empty).extract 0 len

end HKDF
end LeanTLS
