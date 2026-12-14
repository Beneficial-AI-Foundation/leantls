import Challenge.Definitions.LeanTLSSpec.SPECS_FOR_HUMANS.PrivacyAndSecurity.Encryption

namespace LeanTLSProofs

/-- Application data is never sent unencrypted: everything a connection writes goes out as encrypted, authenticated records, each with its own sequence number. Alerts sent once the keys are set up are encrypted the same way. Each such record is a 5-byte header followed by the encrypted content and its type and a 16-byte authentication tag, at most 2^14 + 256 bytes after the header. -/
theorem sent_data_is_encrypted : LeanTLSSpec.sent_data_is_encrypted := sorry

/-- Data from the other side is handed to the application only after its authentication tag has been checked under the current key and record number; a record that fails the check is answered with a fatal bad_record_mac alert. A decrypted record with no content type is refused with unexpected_message, and one longer than the standard allows with record_overflow. -/
theorem received_data_is_authenticated : LeanTLSSpec.received_data_is_authenticated := sorry

/-- Each record is encrypted with its own nonce: the nonce combines the key's IV with the record's sequence number, sequence numbers start at 0 for every new key and go up by one per record, and two records under the same key never share a nonce. When a key reaches its record limit, encryption refuses rather than wrap around. On a client connection this pattern is kept by every write, KeyUpdate, close and read. -/
theorem nonces_are_never_reused : LeanTLSSpec.nonces_are_never_reused := sorry

end LeanTLSProofs
