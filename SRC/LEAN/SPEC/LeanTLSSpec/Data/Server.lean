import CODE.LeanTLS.Server
/-!
# Data for the known-answer checks: Server

Inputs of the server-side checks: the RFC 6979 key and message hash, and sample ClientHello /
ServerHello fields. The checks are in `PROOF/LeanTLSProofs/Vectors/Server.lean` (`decide +kernel`).
-/
namespace LeanTLS.Spec
open LeanTLS TLS13

set_option maxRecDepth 100000

/-! ## ECDSA P-256 signing (RFC 6979 §A.2.5, message "sample", SHA-256) -/

def rfc6979Key : Nat := 0xC9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721
def sampleHash : ByteArray := SHA256.hash (ofString "sample")

/-! ## Messages: each side parses what the other builds -/

def tRandom : ByteArray := mapBytes (fun _ => 7) (zeros 32)
def tSid : ByteArray := mapBytes (fun _ => 9) (zeros 32)
def tPub : ByteArray := mapBytes (fun _ => 5) (zeros 32)

end LeanTLS.Spec
