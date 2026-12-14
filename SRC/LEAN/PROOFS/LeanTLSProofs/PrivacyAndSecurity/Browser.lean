import LeanTLSSpec.SPECS_FOR_HUMANS.«Privacy & Security».Browser
import LeanTLSProofs.Secondary.Rfc9846
import LeanTLSProofs.Secondary.ServerSide
import LeanTLSProofs.Secondary.Engine
import LeanTLSProofs.Secondary.Primitives
import LeanTLSProofs.Secondary.ConstantTime
import LeanTLSProofs.Secondary.Rfc9846Changes
import LeanTLSProofs.Secondary.Mathematics
import LeanTLSProofs.Secondary.Browser
/-!
# Proofs: Privacy & Security / Browser

Each primary spec is the conjunction of secondary specs, each proved by the requirement
theorem of the same name.
-/

namespace LeanTLSProofs

theorem browser_screen_shows_no_control_characters : LeanTLSSpec.browser_screen_shows_no_control_characters := by
  unfold LeanTLSSpec.browser_screen_shows_no_control_characters
  exact ⟨LeanBrowse.BrowserProofs.screen_safe,
    LeanBrowse.BrowserProofs.screen_no_format,
    LeanBrowse.BrowserProofs.dump_safe⟩

theorem browser_requests_cannot_be_bent_by_crafted_links : LeanTLSSpec.browser_requests_cannot_be_bent_by_crafted_links := by
  unfold LeanTLSSpec.browser_requests_cannot_be_bent_by_crafted_links
  exact ⟨LeanBrowse.BrowserProofs.requestTarget_no_dot_spellings,
    LeanBrowse.BrowserProofs.requestTarget_no_crlf,
    LeanBrowse.BrowserProofs.cleanHost_no_crlf⟩

end LeanTLSProofs
