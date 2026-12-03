import CODE.LeanTLS.Messages
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.Record
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.SHA256
/-!
# Lemmas about `LeanTLS.Messages`

Proofs moved out of `CODE/LeanTLS/Messages.lean`: the code module keeps only the implementation.
-/

namespace LeanTLS.TLS13
open LeanTLS.Record
open Parser

/-- The ClientHello is a well-framed handshake message of type 1. -/
theorem parseHs_clientHello (r s : ByteArray) (k : Nat × ByteArray) (host : String)
    (c : Option ByteArray) (rest : ByteArray) (h : (clientHelloBody r s k host c).size < 16777216) :
    parseHs (clientHello r s k host c ++ rest) = some (1, clientHelloBody r s k host c, rest) :=
  parseHs_hsMsg 1 (by decide) _ rest h

end LeanTLS.TLS13

