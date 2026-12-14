import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Privacy & Security: What is sent and received is encrypted and authenticated

Primary specs (shown on veriapps.org; `specs.csv` is generated from these docstrings).
Each is the conjunction of the secondary specs it rests on; the proof of the same name is
in `SRC/LEAN/PROOFS/LeanTLSProofs/PrivacyAndSecurity/Encryption.lean`.
-/

namespace LeanTLSSpec

/--PRIMARY SPEC
Application data is never sent unencrypted: everything a connection writes goes out as
encrypted, authenticated records, each with its own sequence number. Alerts sent once the keys
are set up are encrypted the same way. Each such record is a 5-byte header followed by the
encrypted content and its type and a 16-byte authentication tag, at most 2^14 + 256 bytes after
the header.
-/
def sent_data_is_encrypted : Prop :=
  LeanTLS.Requirements.Spec.T46_app_data ∧
  LeanTLS.Requirements.Spec.T7_record_format ∧
  LeanTLS.Requirements.Spec.T7_alert_sealed ∧
  LeanTLS.Requirements.Spec.T7_alert_sealed_user_canceled

/--PRIMARY SPEC
Data from the other side is handed to the application only after its authentication tag has been
checked under the current key and record number; a record that fails the check is answered with
a fatal bad_record_mac alert. A decrypted record with no content type is refused with
unexpected_message, and one longer than the standard allows with record_overflow.
-/
def received_data_is_authenticated : Prop :=
  LeanTLS.Requirements.Spec.T4_bad_record_mac ∧
  LeanTLS.Requirements.Spec.T4_released_only_if_authentic ∧
  LeanTLS.Requirements.Spec.T9_data ∧
  LeanTLS.Requirements.Spec.T9_bad_record_mac ∧
  LeanTLS.Requirements.Spec.T5_inner_plaintext ∧
  LeanTLS.Requirements.Spec.T5_all_zero ∧
  LeanTLS.Requirements.Spec.T5_too_long

/--PRIMARY SPEC
Each record is encrypted with its own nonce: the nonce combines the key's IV with the record's
sequence number, sequence numbers start at 0 for every new key and go up by one per record, and
two records under the same key never share a nonce. When a key reaches its record limit,
encryption refuses rather than wrap around. On a client connection this pattern is kept by every
write, KeyUpdate, close and read.
-/
def nonces_are_never_reused : Prop :=
  LeanTLS.Requirements.Spec.T1_nonce ∧
  LeanTLS.Requirements.Spec.T2_ofSecret ∧
  LeanTLS.Requirements.Spec.T2_seal ∧
  LeanTLS.Requirements.Spec.T2_seal_none ∧
  LeanTLS.Requirements.Spec.T2_open ∧
  LeanTLS.Requirements.Spec.T2_writes ∧
  LeanTLS.Requirements.Spec.T2_no_nonce_reuse ∧
  LeanTLS.Requirements.Spec.T31_seal_inv

end LeanTLSSpec
