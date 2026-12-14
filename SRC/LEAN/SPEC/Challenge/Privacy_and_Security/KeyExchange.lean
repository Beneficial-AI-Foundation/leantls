import Challenge.Definitions.LeanTLSSpec.SPECS_FOR_HUMANS.PrivacyAndSecurity.KeyExchange

namespace LeanTLSProofs

/-- The other side's key share is checked before use: an X25519 share must be 32 bytes and an all-zero shared secret is refused, and a P-256 share must be a point on the curve in uncompressed form. The P-256 shared secret is then the x-coordinate of the point SEC 1 defines for the two keys. -/
theorem peer_key_shares_are_checked : LeanTLSSpec.peer_key_shares_are_checked := sorry

/-- Every random value a connection uses (the hello random, the session id, private key shares) is taken from a part of the random byte stream that no other value used, also across connections, so no key share is reused, and nothing is kept from one connection to the next. This assumes that the operating system's random number generator delivers fresh random bytes; that part is trusted, not proved. -/
theorem randomness_is_fresh_and_key_shares_are_not_reused : LeanTLSSpec.randomness_is_fresh_and_key_shares_are_not_reused := sorry

end LeanTLSProofs
