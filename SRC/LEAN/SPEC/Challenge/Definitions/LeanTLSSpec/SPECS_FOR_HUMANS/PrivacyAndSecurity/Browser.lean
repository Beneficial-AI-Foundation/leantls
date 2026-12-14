import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Privacy & Security: What the lbrowse text browser shows and sends

Primary specs (shown on veriapps.org; `specs.csv` is generated from these docstrings).
Each is the conjunction of the secondary specs it rests on; the proof of the same name is
in `SRC/LEAN/PROOFS/LeanTLSProofs/PrivacyAndSecurity/Browser.lean`.
-/

namespace LeanTLSSpec

/--PRIMARY SPEC
Whatever a web server sends, the text lbrowse shows for a page (banner, page lines, links,
errors, and the --dump output) contains no terminal control character other than line breaks and
tabs, and no invisible formatting character such as a right-to-left override or a zero-width
space. The colours lbrowse adds itself are not part of this text.
-/
def browser_screen_shows_no_control_characters : Prop :=
  LeanBrowse.BrowserSpec.screen_safe ∧
  LeanBrowse.BrowserSpec.screen_no_format ∧
  LeanBrowse.BrowserSpec.dump_safe

/--PRIMARY SPEC
A crafted link cannot put '.' or '..' segments, in any spelling including percent-encoded ones,
into the path lbrowse requests. Neither that path nor the host name it sends can contain a line
break or a space, so a link cannot add lines to the request.
-/
def browser_requests_cannot_be_bent_by_crafted_links : Prop :=
  LeanBrowse.BrowserSpec.requestTarget_no_dot_spellings ∧
  LeanBrowse.BrowserSpec.requestTarget_no_crlf ∧
  LeanBrowse.BrowserSpec.cleanHost_no_crlf

end LeanTLSSpec
