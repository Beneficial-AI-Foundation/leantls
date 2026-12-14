import LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.Browser
import LeanTLSProofs.Secondary.Rfc9846
import LeanTLSProofs.Secondary.ServerSide
import LeanTLSProofs.Secondary.Engine
import LeanTLSProofs.Secondary.Primitives
import LeanTLSProofs.Secondary.ConstantTime
import LeanTLSProofs.Secondary.Rfc9846Changes
import LeanTLSProofs.Secondary.Mathematics
import LeanTLSProofs.Secondary.Browser
/-!
# Proofs: Correctness / Browser

Each primary spec is the conjunction of secondary specs, each proved by the requirement
theorem of the same name.
-/

namespace LeanTLSProofs

theorem chunked_decoding_inverts_encoding : LeanTLSSpec.chunked_decoding_inverts_encoding := by
  unfold LeanTLSSpec.chunked_decoding_inverts_encoding
  exact LeanBrowse.BrowserProofs.chunked_decode_encode

end LeanTLSProofs
