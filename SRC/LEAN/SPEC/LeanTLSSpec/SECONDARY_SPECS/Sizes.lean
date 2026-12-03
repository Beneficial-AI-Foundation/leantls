import CODE.LeanTLS
import CODE.LeanBrowse
/-!
# Secondary specs: Sizes

Specs that the proof of another spec uses (see `SPEC/DEPENDENCIES.md`). They are proved and checked
like the others, but are not listed on their own in `specs.csv`.
-/

namespace LeanTLSSpec

open LeanTLS in
/--SECONDARY SPEC
A SHA-256 hash is always 32 bytes long.
-/
def hash_size : Prop :=
  ∀ (m : ByteArray),
    (SHA256.hash m).size = 32

open LeanTLS in
/--SECONDARY SPEC
An HMAC-SHA256 code is always 32 bytes long.
-/
def hmac_size : Prop :=
  ∀ (key msg : ByteArray),
    (hmac key msg).size = 32

open LeanTLS LeanTLS.HKDF in
/--SECONDARY SPEC
HKDF-Expand returns exactly as many bytes as were asked for.
-/
def expand_size : Prop :=
  ∀ (prk info : ByteArray) (len : Nat),
    (expand prk info len).size = len

open LeanTLS LeanTLS.TLS13 in
/--SECONDARY SPEC
The TLS 1.3 key-derivation step (HKDF-Expand-Label) returns exactly as many bytes as were asked for.
-/
def expandLabel_size : Prop :=
  ∀ (s : ByteArray) (l : String) (c : ByteArray) (n : Nat),
    (expandLabel s l c n).size = n

end LeanTLSSpec
