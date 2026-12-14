import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Privacy & Security: How the shared secret is agreed

Primary specs (shown on veriapps.org; `specs.csv` is generated from these docstrings).
Each is the conjunction of the secondary specs it rests on; the proof of the same name is
in `SRC/LEAN/PROOFS/LeanTLSProofs/PrivacyAndSecurity/KeyExchange.lean`.
-/

namespace LeanTLSSpec

/--PRIMARY SPEC
The other side's key share is checked before use: an X25519 share must be 32 bytes and an
all-zero shared secret is refused, and a P-256 share must be a point on the curve in
uncompressed form. The P-256 shared secret is then the x-coordinate of the point SEC 1 defines
for the two keys.
-/
def peer_key_shares_are_checked : Prop :=
  LeanTLS.Requirements.Spec.T21_x25519 ∧
  LeanTLS.Requirements.Spec.T39_ec_points ∧
  LeanTLS.Requirements.Spec.T79_ecdh_p256 ∧
  LeanTLS.Requirements.Spec.T79_digits

/--PRIMARY SPEC
Every random value a connection uses (the hello random, the session id, private key shares) is
taken from a part of the random byte stream that no other value used, also across connections,
so no key share is reused, and nothing is kept from one connection to the next. This assumes
that the operating system's random number generator delivers fresh random bytes; that part is
trusted, not proved.
-/
def randomness_is_fresh_and_key_shares_are_not_reused : Prop :=
  LeanTLS.Requirements.Spec.T30_random ∧
  LeanTLS.Requirements.Spec.T93_key_shares

end LeanTLSSpec
