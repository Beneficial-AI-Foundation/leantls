import LeanTLS.Bytes
import LeanTLS.Spec.ChaChaSpec
/-!
# Words the specifications use: octet strings and test vectors

Definitions only, moved here from `Spec/ChaChaProps` and `Spec/AESGCM` so that the
specifications can be stated without importing any proof. Names and namespaces are unchanged.
-/

namespace LeanTLS.Spec.ChaChaProps
open LeanTLS LeanTLS.Spec.ChaCha

/-- A byte array as an octet string. -/
abbrev toL (b : ByteArray) : Octets := b.data.toList

end LeanTLS.Spec.ChaChaProps

namespace LeanTLS.Spec.AESGCM
open LeanTLS

def k3 := ofHex "feffe9928665731c6d6a8f9467308308"

def p3 := ofHex ("d9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72" ++
  "1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255")

def p4 := p3.extract 0 60

def a4 := ofHex "feedfacedeadbeeffeedfacedeadbeefabaddad2"

end LeanTLS.Spec.AESGCM
