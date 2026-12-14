import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSMath.Requirements
/-!
# Proofs of the secondary specs in `SECONDARY_SPECS/Mathematics.lean`

Each is the requirement theorem of the same name.
-/

namespace LeanTLSMath.Requirements.Proofs

theorem T81_orders : LeanTLSMath.Requirements.Spec.T81_orders := by
  unfold LeanTLSMath.Requirements.Spec.T81_orders
  exact ⟨LeanTLSMath.isPrime_iff.mpr (LeanTLSMath.Requirements.T81_orders).1,
    (LeanTLSMath.Requirements.T81_orders).2⟩

set_option maxRecDepth 20000 in
theorem T82_ecdsa_sign : LeanTLSMath.Requirements.Spec.T82_ecdsa_sign := @LeanTLSMath.Requirements.T82_ecdsa_sign

theorem T82_digits : LeanTLSMath.Requirements.Spec.T82_digits := @LeanTLSMath.Requirements.T82_digits

theorem T83_pss_sign : LeanTLSMath.Requirements.Spec.T83_pss_sign := by
  unfold LeanTLSMath.Requirements.Spec.T83_pss_sign
  exact fun n e d p q hp hq hpq hn hed h msg salt sig hs =>
    LeanTLSMath.Requirements.T83_pss_sign n e d p q (LeanTLSMath.isPrime_iff.mp hp)
      (LeanTLSMath.isPrime_iff.mp hq) hpq hn hed h msg salt sig hs

end LeanTLSMath.Requirements.Proofs
