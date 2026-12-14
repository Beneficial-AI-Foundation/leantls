/-!
# HTTP/1.1 chunked transfer coding (RFC 9112 §7.1)

Works on `List UInt8`. Proved: decoding an encoding returns the concatenated chunks
(`decode_encode`), and **truncation is rejected** (`decodeRest_truncated`): the decoder succeeds only
once the zero-size last chunk, the trailer section and its closing empty line have all arrived, so
an input cut anywhere before that point is refused.
-/
namespace LeanBrowse.Chunked

def hexDigitVal (b : UInt8) : Option Nat :=
  if 48 ≤ b ∧ b ≤ 57 then some (b.toNat - 48)
  else if 97 ≤ b ∧ b ≤ 102 then some (b.toNat - 87)
  else if 65 ≤ b ∧ b ≤ 70 then some (b.toNat - 55)
  else none

def hexChar (d : Nat) : UInt8 := if d < 10 then (48 + d).toUInt8 else (87 + d).toUInt8

/-- Hex digits of `n`, most significant first. -/
def hexDigits (n : Nat) : List Nat :=
  if n < 16 then [n] else hexDigits (n / 16) ++ [n % 16]
termination_by n
decreasing_by omega

def fromDigits (l : List Nat) : Nat := l.foldl (fun acc d => acc * 16 + d) 0

theorem fromDigits_append (l : List Nat) (d : Nat) :
    fromDigits (l ++ [d]) = fromDigits l * 16 + d := by
  simp [fromDigits, List.foldl_append]

theorem fromDigits_hexDigits (n : Nat) : fromDigits (hexDigits n) = n := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold hexDigits
    split
    · simp [fromDigits]
    · rw [fromDigits_append, ih (n / 16) (by omega)]
      omega

theorem hexDigits_lt (n : Nat) : ∀ d ∈ hexDigits n, d < 16 := by
  induction n using Nat.strongRecOn with
  | _ n ih =>
    unfold hexDigits
    split
    · intro d hd; simp at hd; omega
    · intro d hd
      simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with hd | hd
      · exact ih (n / 16) (by omega) d hd
      · omega

theorem hexDigitVal_hexChar : ∀ d, d < 16 → hexDigitVal (hexChar d) = some d := by
  decide

def hexBytes (n : Nat) : List UInt8 := (hexDigits n).map hexChar

/-- Consume hex digits: `(value, rest)`. -/
def readHex : List UInt8 → Nat → Nat × List UInt8
  | [], acc => (acc, [])
  | b :: bs, acc =>
    match hexDigitVal b with
    | some d => readHex bs (acc * 16 + d)
    | none => (acc, b :: bs)

theorem readHex_digits (ds : List Nat) (hds : ∀ d ∈ ds, d < 16) (acc : Nat) (rest : List UInt8) :
    readHex (ds.map hexChar ++ 13 :: rest) acc =
      (ds.foldl (fun a d => a * 16 + d) acc, 13 :: rest) := by
  induction ds generalizing acc with
  | nil => simp [readHex, hexDigitVal]
  | cons d ds ih =>
    simp only [List.map_cons, List.cons_append, readHex,
      hexDigitVal_hexChar d (hds d (by simp)), List.foldl_cons]
    exact ih (fun x hx => hds x (by simp [hx])) _

def CRLF : List UInt8 := [13, 10]

def encodeChunk (c : List UInt8) : List UInt8 := hexBytes c.length ++ CRLF ++ c ++ CRLF

/-- `chunk₁ ‖ … ‖ chunkₙ ‖ "0\r\n\r\n"` -/
def encode (chunks : List (List UInt8)) : List UInt8 :=
  (chunks.map encodeChunk).flatten ++ [48, 13, 10, 13, 10]

/-- Skip to just past the next CRLF; `cr`: the previous byte was CR. -/
def skipLineAux : Bool → List UInt8 → Option (List UInt8)
  | _, [] => none
  | cr, c :: rest => if cr && c == 10 then some rest else skipLineAux (c == 13) rest

/-- Skip to just past the next CRLF (drops chunk extensions). -/
def skipLine (l : List UInt8) : Option (List UInt8) := skipLineAux false l

theorem skipLine_crlf (rest : List UInt8) : skipLine (13 :: 10 :: rest) = some rest := rfl

/-- One byte of the trailer-section scanner. States: 0 = at the start of a line, 1 = inside a
line, 2 = CR at the start of a line, 3 = CR inside a line. `none`: the empty line that ends the
trailer section (and the message) is complete. -/
def trailerStep (st : Nat) (c : UInt8) : Option Nat :=
  if c == 13 then some (if st == 0 then 2 else 3)
  else if c == 10 then (if st == 2 then none else if st == 3 then some 0 else some 1)
  else some 1

/-- Skip the trailer section (RFC 9112 §7.1.2: field lines, then an empty line). Returns what
follows the final CRLF; `none` if it never arrives. -/
def skipTrailers : Nat → List UInt8 → Option (List UInt8)
  | _, [] => none
  | st, c :: rest =>
    match trailerStep st c with
    | none => some rest
    | some st' => skipTrailers st' rest

/-- Decode chunks; returns the body and the bytes after the chunked message. -/
def decodeAuxRest : Nat → List UInt8 → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, _, _ => none
  | fuel + 1, l, acc =>
    match l with
    | [] => none
    | b :: _ =>
      if (hexDigitVal b).isNone then none else
      let (n, rest) := readHex l 0
      match skipLine rest with
      | none => none
      | some rest =>
        if n = 0 then (skipTrailers 0 rest).map (acc, ·) else
        match rest.drop n with
        | 13 :: 10 :: rest' => decodeAuxRest fuel rest' (acc ++ rest.take n)
        | _ => none

def decodeAux (fuel : Nat) (l acc : List UInt8) : Option (List UInt8) :=
  (decodeAuxRest fuel l acc).map (·.1)

/-- Decode a chunked message: `(body, bytes after the message)`. Requires the zero-size last
chunk and the complete trailer section (ended by an empty line); trailer fields are dropped. -/
def decodeRest (l : List UInt8) : Option (List UInt8 × List UInt8) := decodeAuxRest (l.length + 1) l []

/-- Decode a chunked body (trailers ignored; bytes after the message are discarded). -/
def decode (l : List UInt8) : Option (List UInt8) := (decodeRest l).map (·.1)

theorem hexBytes_ne_nil (n : Nat) : hexBytes n ≠ [] := by
  unfold hexBytes hexDigits; split <;> simp

theorem decodeAuxRest_encode (chunks : List (List UInt8)) (hne : ∀ c ∈ chunks, c ≠ [])
    (fuel : Nat) (hf : chunks.length < fuel) (acc : List UInt8) :
    decodeAuxRest fuel (encode chunks) acc = some (acc ++ chunks.flatten, []) := by
  induction chunks generalizing fuel acc with
  | nil =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    simp only [encode, List.map_nil, List.flatten_nil, List.nil_append, List.append_nil]
    rfl
  | cons c cs ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    have hc : c ≠ [] := hne c (by simp)
    have hlen : 0 < c.length := List.length_pos_iff.mpr hc
    have hd := hexDigits_lt c.length
    -- the encoded stream starts with hex digits of `c.length`
    obtain ⟨b, bs, hb⟩ : ∃ b bs, hexBytes c.length = b :: bs := by
      cases h : hexBytes c.length with
      | nil => exact absurd h (hexBytes_ne_nil _)
      | cons b bs => exact ⟨b, bs, rfl⟩
    have hfirst : (hexDigitVal b).isSome := by
      have : b ∈ hexBytes c.length := by rw [hb]; simp
      simp only [hexBytes, List.mem_map] at this
      obtain ⟨d, hdm, rfl⟩ := this
      simp [hexDigitVal_hexChar d (hd d hdm)]
    have hstream : encode (c :: cs) =
        (hexDigits c.length).map hexChar ++ 13 :: (10 :: (c ++ 13 :: 10 :: encode cs)) := by
      simp [encode, encodeChunk, hexBytes, CRLF]
    have hread := readHex_digits (hexDigits c.length) hd 0 (10 :: (c ++ 13 :: 10 :: encode cs))
    have hfold : (hexDigits c.length).foldl (fun a d => a * 16 + d) 0 = c.length :=
      fromDigits_hexDigits c.length
    rw [hfold] at hread
    have hdrop : (c ++ 13 :: 10 :: encode cs).drop c.length = 13 :: 10 :: encode cs := by simp
    have htake : (c ++ 13 :: 10 :: encode cs).take c.length = c := by simp
    have hstart : encode (c :: cs) = b :: (bs ++ CRLF ++ c ++ CRLF ++ encode cs) := by
      simp [encode, encodeChunk, hb, CRLF]
    have hnone : (hexDigitVal b).isNone = false := by
      cases h : hexDigitVal b <;> simp_all
    rw [hstart]
    simp only [decodeAuxRest, hnone, Bool.false_eq_true, ite_false]
    rw [← hstart, hstream, hread]
    simp only [skipLine_crlf, Nat.ne_of_gt hlen, ite_false, hdrop, htake]
    rw [ih (fun x hx => hne x (by simp [hx])) f (by simp at hf; omega)]
    simp

theorem decodeAux_encode (chunks : List (List UInt8)) (hne : ∀ c ∈ chunks, c ≠ [])
    (fuel : Nat) (hf : chunks.length < fuel) (acc : List UInt8) :
    decodeAux fuel (encode chunks) acc = some (acc ++ chunks.flatten) := by
  simp [decodeAux, decodeAuxRest_encode chunks hne fuel hf acc]

theorem encode_cons (c : List UInt8) (cs : List (List UInt8)) :
    encode (c :: cs) = encodeChunk c ++ encode cs := by
  simp [encode, List.append_assoc]

theorem length_le_encode (chunks : List (List UInt8)) : chunks.length ≤ (encode chunks).length := by
  induction chunks with
  | nil => simp
  | cons c cs ih =>
    rw [encode_cons]
    simp only [List.length_append, List.length_cons, encodeChunk, CRLF, List.length_nil] at ih ⊢
    omega

/-- **Chunked round-trip**: decoding the encoding of non-empty chunks yields their concatenation. -/
theorem decode_encode (chunks : List (List UInt8)) (hne : ∀ c ∈ chunks, c ≠ []) :
    decode (encode chunks) = some chunks.flatten := by
  unfold decode decodeRest
  rw [decodeAuxRest_encode chunks hne _ ?_ []]
  · simp
  · have := length_le_encode chunks
    omega

/-! ## Truncation

Each parsing step only looks at a prefix of its input, so appending bytes to an accepted input
changes nothing but the leftover (`decodeRest_append`). Hence a cut-off input cannot be accepted. -/

theorem readHex_append (s : List UInt8) : ∀ (l : List UInt8) (acc n : Nat) (r : List UInt8),
    readHex l acc = (n, r) → r ≠ [] → readHex (l ++ s) acc = (n, r ++ s)
  | [], acc, n, r, h, hr => by
    simp only [readHex, Prod.mk.injEq] at h
    exact absurd h.2.symm hr
  | b :: bs, acc, n, r, h, hr => by
    simp only [List.cons_append, readHex] at h ⊢
    cases hb : hexDigitVal b with
    | none => simp only [hb] at h ⊢; cases h; rfl
    | some d => simp only [hb] at h ⊢; exact readHex_append s bs _ n r h hr

theorem skipLineAux_append (s : List UInt8) : ∀ (l : List UInt8) (cr : Bool) (r : List UInt8),
    skipLineAux cr l = some r → skipLineAux cr (l ++ s) = some (r ++ s)
  | [], _, _, h => by simp [skipLineAux] at h
  | c :: rest, cr, r, h => by
    simp only [List.cons_append, skipLineAux] at h ⊢
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      cases h
      rfl
    · rename_i hc
      simp only [hc, Bool.false_eq_true, ↓reduceIte]
      exact skipLineAux_append s rest _ r h

theorem skipLine_append (s : List UInt8) {l r : List UInt8} (h : skipLine l = some r) :
    skipLine (l ++ s) = some (r ++ s) :=
  skipLineAux_append s l false r h

theorem skipTrailers_append (s : List UInt8) : ∀ (l : List UInt8) (st : Nat) (r : List UInt8),
    skipTrailers st l = some r → skipTrailers st (l ++ s) = some (r ++ s)
  | [], _, _, h => by simp [skipTrailers] at h
  | c :: rest, st, r, h => by
    simp only [List.cons_append, skipTrailers] at h ⊢
    cases ht : trailerStep st c with
    | none => simp only [ht] at h ⊢; cases h; rfl
    | some st' => simp only [ht] at h ⊢; exact skipTrailers_append s rest st' r h

theorem decodeAuxRest_append (s : List UInt8) : ∀ (fuel fuel' : Nat) (l acc : List UInt8)
    (x : List UInt8 × List UInt8), decodeAuxRest fuel l acc = some x → fuel ≤ fuel' →
    decodeAuxRest fuel' (l ++ s) acc = some (x.1, x.2 ++ s)
  | 0, _, _, _, _, h, _ => by simp [decodeAuxRest] at h
  | _ + 1, _, [], _, _, h, _ => by simp [decodeAuxRest] at h
  | f + 1, fuel', b :: bs, acc, x, h, hle => by
    obtain ⟨f', rfl⟩ : ∃ f', fuel' = f' + 1 := ⟨fuel' - 1, by omega⟩
    simp only [decodeAuxRest, List.cons_append] at h ⊢
    split at h
    · simp at h
    · rename_i hb
      simp only [hb]
      rcases hr : readHex (b :: bs) 0 with ⟨n, rest⟩
      rw [hr] at h
      simp only at h
      cases hs : skipLine rest with
      | none => rw [hs] at h; simp at h
      | some rest2 =>
        rw [hs] at h
        simp only at h
        have hrest : rest ≠ [] := by rintro rfl; simp [skipLine, skipLineAux] at hs
        have hr' := readHex_append s (b :: bs) 0 n rest hr hrest
        simp only [List.cons_append] at hr'
        rw [hr']
        simp only
        rw [skipLine_append s hs]
        simp only
        by_cases hn : n = 0
        · simp only [hn, ↓reduceIte] at h ⊢
          cases ht : skipTrailers 0 rest2 with
          | none => rw [ht] at h; simp at h
          | some r3 =>
            rw [ht] at h
            simp only [Option.map_some, Option.some.injEq] at h
            subst h
            rw [skipTrailers_append s rest2 0 r3 ht]
            simp
        · simp only [hn, ↓reduceIte] at h ⊢
          split at h
          · rename_i rest' hd
            have hlt : n < rest2.length := by
              have := congrArg List.length hd
              simp only [List.length_drop, List.length_cons] at this
              omega
            rw [List.drop_append_of_le_length (by omega), hd,
              List.take_append_of_le_length (by omega)]
            simp only [List.cons_append]
            exact decodeAuxRest_append s f f' rest' _ x h (by omega)
          · simp at h

theorem decodeRest_append {l : List UInt8} (s : List UInt8) {x : List UInt8 × List UInt8}
    (h : decodeRest l = some x) : decodeRest (l ++ s) = some (x.1, x.2 ++ s) :=
  decodeAuxRest_append s _ _ l [] x h (by simp only [List.length_append]; omega)

/-- **Truncation is rejected.** If `decodeRest l` accepts a chunked message and leaves `rest`
unconsumed, then `l` cut at any point `k` before the end of that message is refused. So a chunked
body is accepted only after its zero-size last chunk, its trailer section and the final CRLF have
all arrived. -/
theorem decodeRest_truncated {l b rest : List UInt8} (h : decodeRest l = some (b, rest))
    (k : Nat) (hk : k < l.length - rest.length) : decodeRest (l.take k) = none := by
  cases hp : decodeRest (l.take k) with
  | none => rfl
  | some y =>
    have := decodeRest_append (l.drop k) hp
    rw [List.take_append_drop, h] at this
    simp only [Option.some.injEq, Prod.mk.injEq] at this
    have hlen := congrArg List.length this.2
    simp only [List.length_append, List.length_drop] at hlen
    omega

/-- The same for `decode`, when nothing follows the message. -/
theorem decode_truncated {l b : List UInt8} (h : decodeRest l = some (b, [])) (k : Nat)
    (hk : k < l.length) : decode (l.take k) = none := by
  simp [decode, decodeRest_truncated h k (by simpa using hk)]

end LeanBrowse.Chunked
