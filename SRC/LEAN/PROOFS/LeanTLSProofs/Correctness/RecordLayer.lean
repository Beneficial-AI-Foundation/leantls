import LeanTLSSpec.SPECS_FOR_HUMANS.Correctness.RecordLayer
import LeanTLSProofs.Secondary.Rfc9846
import LeanTLSProofs.Secondary.ServerSide
import LeanTLSProofs.Secondary.Engine
import LeanTLSProofs.Secondary.Primitives
import LeanTLSProofs.Secondary.ConstantTime
import LeanTLSProofs.Secondary.Rfc9846Changes
import LeanTLSProofs.Secondary.Mathematics
import LeanTLSProofs.Secondary.Browser
/-!
# Proofs: Correctness / RecordLayer

Each primary spec is the conjunction of secondary specs, each proved by the requirement
theorem of the same name.
-/

namespace LeanTLSProofs

theorem records_sent_are_well_formed : LeanTLSSpec.records_sent_are_well_formed := by
  unfold LeanTLSSpec.records_sent_are_well_formed
  exact ⟨LeanTLS.Requirements.Proofs.T7_sent_length,
    LeanTLS.Requirements.Proofs.T34_records,
    LeanTLS.Requirements.Proofs.T46_fragments,
    LeanTLS.Requirements.Proofs.T46_record_headers,
    LeanTLS.Requirements.Proofs.T71_alignment,
    LeanTLS.Requirements.Proofs.T6_plain_fragment,
    LeanTLS.Requirements.Proofs.T52_record⟩

end LeanTLSProofs
