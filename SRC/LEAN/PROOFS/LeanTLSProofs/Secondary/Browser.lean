import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Proofs of the secondary specs in `SECONDARY_SPECS/Browser.lean`

Each is the theorem of the same name in `SRC/LEAN/CODE/LeanBrowse`.
-/

namespace LeanBrowse.BrowserProofs

theorem screen_safe : BrowserSpec.screen_safe := LeanBrowse.screen_safe

theorem screen_no_format : BrowserSpec.screen_no_format := LeanBrowse.screen_no_format

theorem dump_safe : BrowserSpec.dump_safe := LeanBrowse.dump_safe

theorem requestTarget_no_dot_spellings : BrowserSpec.requestTarget_no_dot_spellings :=
  LeanBrowse.requestTarget_no_dot_spellings

theorem requestTarget_no_crlf : BrowserSpec.requestTarget_no_crlf :=
  LeanBrowse.requestTarget_no_crlf

theorem cleanHost_no_crlf : BrowserSpec.cleanHost_no_crlf := LeanBrowse.cleanHost_no_crlf

theorem chunked_decode_encode : BrowserSpec.chunked_decode_encode :=
  @LeanBrowse.Chunked.decode_encode

end LeanBrowse.BrowserProofs
