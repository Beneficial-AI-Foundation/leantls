import CODE.LeanBrowse.Url
/-!
# Lemmas about `LeanBrowse.Url`

Proofs moved out of `CODE/LeanBrowse/Url.lean`: the code module keeps only the implementation.
-/

namespace LeanBrowse

/-- **No `..` survives normalization**, so a resolved link can never climb above `/`. -/
theorem removeDots_no_dotdot (segs acc : List String) (h : ".." ∉ acc) :
    ".." ∉ removeDots segs acc := by
  induction segs generalizing acc with
  | nil => simpa [removeDots] using h
  | cons s rest ih =>
    unfold removeDots
    split
    · exact ih acc h
    · split
      · exact ih acc.tail (fun hm => h (List.mem_of_mem_tail hm))
      · apply ih
        intro hm
        cases hm with
        | head => contradiction
        | tail _ hm => exact h hm

theorem removeDots_no_dot (segs acc : List String) (h : "." ∉ acc) :
    "." ∉ removeDots segs acc := by
  induction segs generalizing acc with
  | nil => simpa [removeDots] using h
  | cons s rest ih =>
    unfold removeDots
    split
    · exact ih acc h
    · split
      · exact ih acc.tail (fun hm => h (List.mem_of_mem_tail hm))
      · apply ih
        intro hm
        cases hm with
        | head => contradiction
        | tail _ hm => exact h hm

end LeanBrowse

