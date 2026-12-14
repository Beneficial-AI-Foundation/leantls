import Challenge.Definitions.LeanTLSSpec.SPECS_FOR_HUMANS.PrivacyAndSecurity.KeyLimits

namespace LeanTLSProofs

/-- No key encrypts more than 2^24 records, below the limits RFC 9846 sets for both cipher suites: before a write would reach the limit the connection first switches to a new key with a KeyUpdate, and if it cannot, encryption refuses. At most 2^48 - 4 KeyUpdates are sent per connection, and a request for the other side to update is not repeated until it answers. -/
theorem keys_are_changed_before_their_limits : LeanTLSSpec.keys_are_changed_before_their_limits := sorry

/-- A KeyUpdate from the other side switches the receiving key only once that message itself has been received and checked under the old key; if it asks for an update in return, the answer is sent under the old sending key before that key changes. A malformed KeyUpdate is refused with illegal_parameter or unexpected_message, and so is any other unexpected message after the handshake. -/
theorem key_update_changes_keys_in_step : LeanTLSSpec.key_update_changes_keys_in_step := sorry

end LeanTLSProofs
