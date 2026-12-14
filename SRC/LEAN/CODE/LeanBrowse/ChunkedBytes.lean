import LeanBrowse.Chunked
/-!
# The chunked decoder on a `ByteArray`

`Chunked.decodeRest` works on `List UInt8`, which costs a list cell per byte. `decodeRestB` is the
same decoder over a `ByteArray` with an index: no list is built, the body is a `ByteArray`
appended in place, so a response of `n` bytes needs `O(n)` bytes of memory. Proved:
`decodeRestB_eq` (it computes exactly what `decodeRest` computes, so `decode_encode` and
`decodeRest_truncated` apply to it) and `decodeRestB_size` (the body is never larger than the
input).
-/
namespace LeanBrowse.Chunked

/-- `readHex` from index `i`: the value and the index of the first non-digit. -/
def readHexB (b : ByteArray) (i acc : Nat) : Nat × Nat :=
  if h : i < b.size then
    match hexDigitVal b[i] with
    | some d => readHexB b (i + 1) (acc * 16 + d)
    | none => (acc, i)
  else (acc, i)
termination_by b.size - i

/-- `skipLineAux` from index `i`: the index just past the next CRLF. -/
def skipLineAuxB (b : ByteArray) (cr : Bool) (i : Nat) : Option Nat :=
  if h : i < b.size then
    if cr && b[i] == 10 then some (i + 1) else skipLineAuxB b (b[i] == 13) (i + 1)
  else none
termination_by b.size - i

/-- `skipTrailers` from index `i`. -/
def skipTrailersB (b : ByteArray) (st i : Nat) : Option Nat :=
  if h : i < b.size then
    match trailerStep st b[i] with
    | none => some (i + 1)
    | some st' => skipTrailersB b st' (i + 1)
  else none
termination_by b.size - i

/-- `decodeAuxRest` from index `i`: the body and the index where the message ends. -/
def decodeAuxRestB (b : ByteArray) : Nat → Nat → ByteArray → Option (ByteArray × Nat)
  | 0, _, _ => none
  | fuel + 1, i, acc =>
    if h : i < b.size then
      if (hexDigitVal b[i]).isNone then none else
      let (n, j) := readHexB b i 0
      match skipLineAuxB b false j with
      | none => none
      | some k =>
        if n = 0 then (skipTrailersB b 0 k).map (acc, ·) else
        if h2 : k + n + 1 < b.size then
          if b[k + n] == 13 && b[k + n + 1] == 10 then
            decodeAuxRestB b fuel (k + n + 2) (acc ++ b.extract k (k + n))
          else none
        else none
    else none

/-- Decode a chunked message held in a `ByteArray`: the body and the index just past the
message. -/
def decodeRestB (b : ByteArray) : Option (ByteArray × Nat) := decodeAuxRestB b (b.size + 1) 0 .empty

theorem drop_getElem_cons (b : ByteArray) (i : Nat) (h : i < b.size) :
    b.data.toList.drop i = b[i] :: b.data.toList.drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  rfl

theorem drop_size_le (b : ByteArray) (i : Nat) (h : ¬ i < b.size) : b.data.toList.drop i = [] := by
  apply List.drop_of_length_le
  simp only [Array.length_toList, ByteArray.size_data] at *
  omega

theorem readHexB_eq (b : ByteArray) (i acc : Nat) :
    readHex (b.data.toList.drop i) acc =
      ((readHexB b i acc).1, b.data.toList.drop (readHexB b i acc).2) := by
  rw [readHexB]
  split
  · rename_i h
    rw [drop_getElem_cons b i h]
    simp only [readHex]
    cases hd : hexDigitVal b[i] with
    | none =>
      dsimp only
      rw [← drop_getElem_cons b i h]
    | some d => exact readHexB_eq b (i + 1) (acc * 16 + d)
  · rename_i h
    rw [drop_size_le b i h]
    rfl
termination_by b.size - i

theorem readHexB_ge (b : ByteArray) (i acc : Nat) : i ≤ (readHexB b i acc).2 := by
  rw [readHexB]
  split
  · split
    · have := readHexB_ge b (i + 1) (acc * 16 + ‹Nat›); omega
    · exact Nat.le_refl _
  · exact Nat.le_refl _
termination_by b.size - i

theorem skipLineAuxB_eq (b : ByteArray) (cr : Bool) (i : Nat) :
    skipLineAux cr (b.data.toList.drop i) = (skipLineAuxB b cr i).map (b.data.toList.drop ·) := by
  rw [skipLineAuxB]
  split
  · rename_i h
    rw [drop_getElem_cons b i h]
    simp only [skipLineAux]
    split
    · rfl
    · exact skipLineAuxB_eq b _ (i + 1)
  · rename_i h
    rw [drop_size_le b i h]
    rfl
termination_by b.size - i

theorem skipLineAuxB_gt (b : ByteArray) (cr : Bool) (i k : Nat) (h : skipLineAuxB b cr i = some k) :
    i < k := by
  rw [skipLineAuxB] at h
  split at h
  · split at h
    · cases h; omega
    · have := skipLineAuxB_gt b _ (i + 1) k h; omega
  · cases h
termination_by b.size - i

theorem skipTrailersB_eq (b : ByteArray) (st i : Nat) :
    skipTrailers st (b.data.toList.drop i) = (skipTrailersB b st i).map (b.data.toList.drop ·) := by
  rw [skipTrailersB]
  split
  · rename_i h
    rw [drop_getElem_cons b i h]
    simp only [skipTrailers]
    cases hd : trailerStep st b[i] with
    | none => rfl
    | some st' => exact skipTrailersB_eq b st' (i + 1)
  · rename_i h
    rw [drop_size_le b i h]
    rfl
termination_by b.size - i

theorem extract_toList (b : ByteArray) (k n : Nat) :
    (b.extract k (k + n)).data.toList = (b.data.toList.drop k).take n := by
  simp [ByteArray.data_extract, Array.toList_extract, List.extract]

theorem decodeAuxRestB_eq (b : ByteArray) : ∀ (fuel i : Nat) (acc : ByteArray),
    decodeAuxRest fuel (b.data.toList.drop i) acc.data.toList =
      (decodeAuxRestB b fuel i acc).map (fun x => (x.1.data.toList, b.data.toList.drop x.2))
  | 0, _, _ => rfl
  | fuel + 1, i, acc => by
    simp only [decodeAuxRestB]
    split
    · rename_i h
      rw [drop_getElem_cons b i h]
      simp only [decodeAuxRest]
      rw [← drop_getElem_cons b i h]
      split
      · rfl
      · rw [readHexB_eq]
        dsimp only
        rw [skipLine, skipLineAuxB_eq]
        cases hs : skipLineAuxB b false (readHexB b i 0).2 with
        | none => rfl
        | some k =>
          simp only [Option.map_some]
          split
          · rw [skipTrailersB_eq]
            cases skipTrailersB b 0 k <;> rfl
          · rw [List.drop_drop]
            by_cases h2 : k + (readHexB b i 0).1 + 1 < b.size
            · rw [dif_pos h2, drop_getElem_cons b _ (by omega), drop_getElem_cons b (k + _ + 1) h2]
              by_cases hc : (b[k + (readHexB b i 0).1] == 13 && b[k + (readHexB b i 0).1 + 1] == 10) = true
              · simp only [Bool.and_eq_true, beq_iff_eq] at hc
                rw [if_pos (by simp [hc])]
                simp only [hc]
                rw [show k + (readHexB b i 0).1 + 1 + 1 = k + (readHexB b i 0).1 + 2 by omega,
                  ← decodeAuxRestB_eq b fuel _ (acc ++ b.extract k (k + (readHexB b i 0).1))]
                simp [ByteArray.data_append]
              · rw [if_neg (by simpa using hc)]
                simp only [Bool.and_eq_true, beq_iff_eq, not_and] at hc
                by_cases h13 : b[k + (readHexB b i 0).1] = 13
                · have h10 := hc h13
                  simp [h13, h10]
                · simp [h13]
            · rw [dif_neg h2]
              have hl : (b.data.toList.drop (k + (readHexB b i 0).1)).length ≤ 1 := by
                simp only [List.length_drop, Array.length_toList, ByteArray.size_data]; omega
              match hd : b.data.toList.drop (k + (readHexB b i 0).1), hl with
              | [], _ => rfl
              | [_], _ => split <;> simp_all
    · rename_i h
      rw [drop_size_le b i h]
      rfl

/-- **The `ByteArray` decoder computes what the list decoder computes.** -/
theorem decodeRestB_eq (b : ByteArray) :
    (decodeRestB b).map (fun x => (x.1.data.toList, b.data.toList.drop x.2)) = decodeRest b.data.toList := by
  rw [decodeRestB, ← decodeAuxRestB_eq]
  simp [decodeRest]

theorem decodeAuxRestB_size (b : ByteArray) : ∀ (fuel i : Nat) (acc : ByteArray) (x : ByteArray × Nat),
    acc.size ≤ i → decodeAuxRestB b fuel i acc = some x → x.1.size ≤ b.size
  | 0, _, _, _, _, h => by simp [decodeAuxRestB] at h
  | fuel + 1, i, acc, x, ha, h => by
    simp only [decodeAuxRestB] at h
    split at h
    · rename_i hi
      split at h
      · cases h
      · have hr := readHexB_ge b i 0
        split at h
        · cases h
        · rename_i k hk
          have hkg := skipLineAuxB_gt b false _ k hk
          split at h
          · cases hst : skipTrailersB b 0 k <;> simp [hst] at h
            subst h; dsimp only; omega
          · split at h
            · rename_i h2
              split at h
              · apply decodeAuxRestB_size b fuel _ _ x _ h
                simp only [ByteArray.size_append, ByteArray.size_extract]
                omega
              · cases h
            · cases h
    · cases h

/-- **The decoded body is never larger than the input** (so the memory a chunked response
needs is bounded by its size on the wire, which the read loop caps at `maxResponseSize`). -/
theorem decodeRestB_size (b body : ByteArray) (j : Nat) (h : decodeRestB b = some (body, j)) :
    body.size ≤ b.size :=
  decodeAuxRestB_size b _ 0 .empty _ (by simp) h

end LeanBrowse.Chunked
