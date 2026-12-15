import Challenge.Definitions.LeanTLSSpec.SPECS_FOR_HUMANS.PrivacyAndSecurity.Browser

namespace LeanTLSProofs

/-- Whatever a web server sends, the text lbrowse shows for a page (banner, page lines, links, errors, and the --dump output) contains no terminal control character other than line breaks and tabs, and no invisible formatting character such as a right-to-left override or a zero-width space. The colours lbrowse adds itself are not part of this text. -/
theorem browser_screen_shows_no_control_characters : LeanTLSSpec.browser_screen_shows_no_control_characters := sorry

/-- A crafted link cannot put '.' or '..' segments, in any spelling including percent-encoded ones, into the path lbrowse requests. Neither that path nor the host name it sends can contain a line break or a space, so a link cannot add lines to the request. -/
theorem browser_requests_cannot_be_bent_by_crafted_links : LeanTLSSpec.browser_requests_cannot_be_bent_by_crafted_links := sorry

end LeanTLSProofs
