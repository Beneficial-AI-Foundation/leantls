import Challenge.Definitions.LeanTLSSpec.SPECS_FOR_HUMANS.Stability.Limits

namespace LeanTLSProofs

/-- Whatever certificates a server sends, building the certificate path makes at most 9 x (8 + R) signature checks, where R is the number of trusted root certificates, and every RSA key among the server's certificates has a modulus under 8192 bits and an exponent under 2^32. -/
theorem certificate_checking_work_is_bounded : LeanTLSSpec.certificate_checking_work_is_bounded := sorry

end LeanTLSProofs
