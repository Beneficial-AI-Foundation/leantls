import Challenge.Definitions.LeanTLSSpec.SPECS_FOR_HUMANS.Stability.ErrorHandling

namespace LeanTLSProofs

/-- After a fatal error the connection is marked failed: it sends at most the one alert for that error, and from then on writing, reading, KeyUpdate and closing send and receive nothing. Every alert LeanTLS sends is fatal except close_notify and user_canceled, and a fatal alert from the other side ends the read with an error without sending anything back. -/
theorem fatal_error_ends_the_connection : LeanTLSSpec.fatal_error_ends_the_connection := sorry

/-- Records that are too long, empty handshake or alert fragments, change_cipher_spec records outside the one place the standard allows them, records of the wrong type, and records that interrupt a half-received handshake message are refused with record_overflow or unexpected_message, by the client and by the server, during and after the handshake. Every handshake message the client or server refuses ends the handshake with the matching alert. -/
theorem unexpected_records_are_refused : LeanTLSSpec.unexpected_records_are_refused := sorry

/-- A read reports the end of the data only after an authenticated close_notify alert from the other side; if the connection just drops, the read fails with a truncation error, so a cut-off transfer is never taken for a complete one. close_notify and user_canceled are sent as warnings, user_canceled is always followed by close_notify, and the client ignores session tickets from the server. -/
theorem connections_close_cleanly : LeanTLSSpec.connections_close_cleanly := sorry

end LeanTLSProofs
