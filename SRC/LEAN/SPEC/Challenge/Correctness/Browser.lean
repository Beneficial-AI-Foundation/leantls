import Challenge.Definitions.LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.Browser

namespace LeanTLSProofs

/-- When a web server sends a page in chunked form, lbrowse's decoder returns exactly the data that was split into chunks, for any list of non-empty chunks. -/
theorem chunked_decoding_inverts_encoding : LeanTLSSpec.chunked_decoding_inverts_encoding := sorry

end LeanTLSProofs
