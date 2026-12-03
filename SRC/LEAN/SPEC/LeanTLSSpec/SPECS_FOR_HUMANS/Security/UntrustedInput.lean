import CODE.LeanTLS
import CODE.LeanBrowse
/-!
# Security: Untrusted input

Reading certificate data received from the network stays inside the bytes that were received.
-/

namespace LeanTLSSpec

open LeanTLS LeanTLS.ASN1 in
/--PRIMARY SPEC
When the certificate reader finds an element in received data, the element starts where it was asked
to look, its contents come after its header, and it ends inside the received data: it never points
past the end of what arrived.
-/
def tlv_bounds : Prop :=
  ∀ (b : ByteArray) (i : Nat) (t : TLV) (h : tlv b i = some t),
    t.hdr = i ∧ i < t.start ∧ t.start ≤ t.stop ∧ t.stop ≤ b.size

end LeanTLSSpec
