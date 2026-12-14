import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Privacy & Security: Keys are replaced before they wear out

Primary specs (shown on veriapps.org; `specs.csv` is generated from these docstrings).
Each is the conjunction of the secondary specs it rests on; the proof of the same name is
in `SRC/LEAN/PROOFS/LeanTLSProofs/PrivacyAndSecurity/KeyLimits.lean`.
-/

namespace LeanTLSSpec

/--PRIMARY SPEC
No key encrypts more than 2^24 records, below the limits RFC 9846 sets for both cipher suites:
before a write would reach the limit the connection first switches to a new key with a
KeyUpdate, and if it cannot, encryption refuses. At most 2^48 - 4 KeyUpdates are sent per
connection, and a request for the other side to update is not repeated until it answers.
-/
def keys_are_changed_before_their_limits : Prop :=
  LeanTLS.Requirements.Spec.T96_key_usage ∧
  LeanTLS.Requirements.Spec.T97_key_update_limits

/--PRIMARY SPEC
A KeyUpdate from the other side switches the receiving key only once that message itself has
been received and checked under the old key; if it asks for an update in return, the answer is
sent under the old sending key before that key changes. A malformed KeyUpdate is refused with
illegal_parameter or unexpected_message, and so is any other unexpected message after the
handshake.
-/
def key_update_changes_keys_in_step : Prop :=
  LeanTLS.Requirements.Spec.T32_key_update ∧
  LeanTLS.Requirements.Spec.T85_read_keys ∧
  LeanTLS.Requirements.Spec.T20_post_handshake

end LeanTLSSpec
