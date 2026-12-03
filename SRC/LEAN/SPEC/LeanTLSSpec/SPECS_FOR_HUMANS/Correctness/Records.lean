import CODE.LeanTLS
import CODE.LeanBrowse
/-!
# Correctness: Records

Packing data into TLS records and handshake messages, and unpacking them again, gives back exactly
what was packed.
-/

namespace LeanTLSSpec

open LeanTLS LeanTLS.Record in
/--PRIMARY SPEC
A protected TLS record, split into its 5-byte header and its body and opened with the same key, IV
and sequence number, gives back exactly the original content and content type (any type except 0,
which TLS reserves).
-/
def openRecord_sealRecord : Prop :=
  ∀ (key iv : ByteArray) (seq : Nat) (ty : UInt8) (hty : ty ≠ 0) (c : ByteArray),
    let r := sealRecord key iv seq ty c
    openRecord key iv seq (r.extract 0 5) (r.extract 5 r.size) = some (c, ty)

open LeanTLS LeanTLS.TLS13 LeanTLS.Record in
/--PRIMARY SPEC
The client's opening message (ClientHello), if its body is shorter than 16 MiB, is read back as a
handshake message of type 1 with exactly that body, leaving the bytes after it untouched.
-/
def parseHs_clientHello : Prop :=
  ∀ (r s : ByteArray) (k : Nat × ByteArray) (host : String) (c : Option ByteArray) (rest : ByteArray) (h : (clientHelloBody r s k host c).size < 16777216),
    parseHs (clientHello r s k host c ++ rest) = some (1, clientHelloBody r s k host c, rest)

end LeanTLSSpec
