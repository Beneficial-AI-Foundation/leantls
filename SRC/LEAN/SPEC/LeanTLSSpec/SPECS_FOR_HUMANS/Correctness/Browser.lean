import CODE.LeanTLS
import CODE.LeanBrowse
/-!
# Correctness: Browser

The browser decodes web pages sent in pieces correctly, and handles URLs, responses and HTML as
intended in worked examples.
-/

namespace LeanTLSSpec

open LeanBrowse LeanBrowse.Chunked in
/--PRIMARY SPEC
A web page sent in pieces ("chunked" transfer coding, RFC 9112) is put back together exactly:
decoding the pieces gives the original bytes, provided no piece is empty.
-/
def decode_encode : Prop :=
  ∀ (chunks : List (List UInt8)) (hne : ∀ c ∈ chunks, c ≠ []),
    decode (encode chunks) = some chunks.flatten

end LeanTLSSpec
