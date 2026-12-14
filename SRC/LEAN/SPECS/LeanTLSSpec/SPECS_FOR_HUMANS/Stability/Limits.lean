import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Stability: Bounded work on hostile input

Primary specs (shown on veriapps.org; `specs.csv` is generated from these docstrings).
Each is the conjunction of the secondary specs it rests on; the proof of the same name is
in `SRC/LEAN/PROOFS/LeanTLSProofs/Stability/Limits.lean`.
-/

namespace LeanTLSSpec

/--PRIMARY SPEC
Whatever certificates a server sends, building the certificate path makes at most 9 x (8 + R)
signature checks, where R is the number of trusted root certificates, and every RSA key among
the server's certificates has a modulus under 8192 bits and an exponent under 2^32.
-/
def certificate_checking_work_is_bounded : Prop :=
  LeanTLS.Requirements.Spec.T40b_work

end LeanTLSSpec
