import CODE.LeanTLS
import CODE.LeanBrowse
/-!
# Secondary specs: Records

Specs that the proof of another spec uses (see `SPEC/DEPENDENCIES.md`). They are proved and checked
like the others, but are not listed on their own in `specs.csv`.
-/

namespace LeanTLSSpec

open LeanTLS LeanTLS.Record in
/--SECONDARY SPEC
Unpacking a record's inner content gives back the content and its type, however many padding zeros
were added after them, for any type except 0.
-/
def parseInner_inner : Prop :=
  ∀ (c : ByteArray) (ty : UInt8) (hty : ty ≠ 0) (k : Nat),
    parseInner (inner c ty k) = some (c, ty)

open LeanTLS LeanTLS.Record in
/--SECONDARY SPEC
A handshake message (type below 256, body shorter than 16 MiB) is read back exactly, and the bytes
that follow it are left untouched for the next message.
-/
def parseHs_hsMsg : Prop :=
  ∀ (ty : Nat) (hty : ty < 256) (body rest : ByteArray) (hlen : body.size < 16777216),
    parseHs (hsMsg ty body ++ rest) = some (ty, body, rest)

end LeanTLSSpec
