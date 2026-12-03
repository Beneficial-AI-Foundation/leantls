import CODE.LeanTLS.X509
import PROOF.LeanTLSProofs.Lemmas.LeanTLS.EC
/-!
# Lemmas about `LeanTLS.X509`

Proofs moved out of `CODE/LeanTLS/X509.lean`: the code module keeps only the implementation.
-/

namespace LeanTLS.X509
open ASN1

/-- **A wildcard covers exactly one label.** -/
theorem matchLabels_wild_one (ps hs : List String) (h : matchLabels ("*" :: ps) hs = true) :
    hs.length = ps.length + 1 := by
  cases hs with
  | nil => simp [matchLabels] at h
  | cons x xs =>
    simp [matchLabels] at h
    obtain ⟨⟨_, rfl⟩, _⟩ := h
    simp

/-- **A wildcard never matches the bare parent domain** (`*.example.com` ≠ `example.com`). -/
theorem matchLabels_wild_not_parent (ps : List String) : matchLabels ("*" :: ps) ps = false := by
  cases h : matchLabels ("*" :: ps) ps
  · rfl
  · have := matchLabels_wild_one ps ps h; omega

/-- **No wildcard on public suffixes**: `*.com` matches nothing. -/
theorem matchLabels_wild_tld (tld : String) (hs : List String) :
    matchLabels ["*", tld] hs = false := by
  cases hs with
  | nil => rfl
  | cons x xs => simp [matchLabels]

end LeanTLS.X509

