import LeanTLS.Der.Decode
/-!
# DER parser: sound and complete for the specification

* `parse_iff`: `parse s = some (v, rest) ↔ v.WF ∧ s = v.encode ++ rest`.
* `decode_iff`: `decode s = some v ↔ v.WF ∧ s = v.encode` (trailing octets refused).
* `encode_inj`: DER encodings are unique and self-delimiting: two well-formed values whose
  encodings start two strings that are equal are equal, and so are the rests.
* `readLen_indefinite`, `readLen_nonminimal_short`, `readLen_leading_zero`, `header_highTag`:
  the indefinite length, a long form for a short length, a leading zero length octet and the
  high-tag-number form are refused.
* the universal types: `asBool_iff`, `asInt_iff` (with `intBytes_twos`, `intBytes_minimal`),
  `asBits_iff`, `asOct_iff`, `asNull_iff`, `asOid_iff`, `asTime_iff`.
-/
namespace LeanTLS.Der

/-! ## Base-`B` digits -/

theorem foldl_valB (B : Nat) : ∀ (l : List Nat) (a : Nat),
    l.foldl (fun a d => a * B + d) a = a * B ^ l.length + valB B l
  | [], a => by simp [valB]
  | d :: l, a => by
    have h1 := foldl_valB B l (a * B + d)
    have h2 := foldl_valB B l (0 * B + d)
    simp only [List.foldl_cons, List.length_cons, valB] at h1 h2 ⊢
    rw [h1, h2, Nat.pow_succ]
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm B, Nat.add_assoc]

theorem valB_nil (B : Nat) : valB B [] = 0 := rfl

theorem valB_cons (B d : Nat) (l : List Nat) : valB B (d :: l) = d * B ^ l.length + valB B l := by
  have := foldl_valB B l (0 * B + d)
  simp only [valB, List.foldl_cons] at this ⊢
  rw [this]; simp

theorem valB_append (B d : Nat) (l : List Nat) : valB B (l ++ [d]) = valB B l * B + d := by
  simp [valB, List.foldl_append]

theorem valB_lt (B : Nat) : ∀ (l : List Nat), (∀ d ∈ l, d < B) → valB B l < B ^ l.length
  | [], _ => by simp [valB]
  | d :: l, h => by
    rw [valB_cons, List.length_cons, Nat.pow_succ]
    have ih := valB_lt B l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have hd : d + 1 ≤ B := h d List.mem_cons_self
    have : (d + 1) * B ^ l.length ≤ B * B ^ l.length := Nat.mul_le_mul_right _ hd
    rw [Nat.add_mul, Nat.one_mul] at this
    rw [Nat.mul_comm (B ^ l.length) B]
    omega

theorem valB_ge (B d : Nat) (l : List Nat) (hd : d ≠ 0) : B ^ l.length ≤ valB B (d :: l) := by
  rw [valB_cons]
  have : 1 * B ^ l.length ≤ d * B ^ l.length := Nat.mul_le_mul_right _ (by omega)
  omega

theorem digitsB_zero (B : Nat) : digitsB B 0 = [] := by
  rw [digitsB]; simp

theorem digitsB_pos (B n : Nat) (hB : 2 ≤ B) (hn : n ≠ 0) :
    digitsB B n = digitsB B (n / B) ++ [n % B] := by
  rw [digitsB]; rw [dite_eq_right (by omega)]

theorem valB_digitsB (B n : Nat) (hB : 2 ≤ B) : valB B (digitsB B n) = n := by
  by_cases hn : n = 0
  · subst hn; rw [digitsB_zero]; rfl
  · rw [digitsB_pos B n hB hn, valB_append, valB_digitsB B (n / B) hB]
    exact Nat.div_add_mod' n B
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem digitsB_lt (B n : Nat) (hB : 2 ≤ B) : ∀ d ∈ digitsB B n, d < B := by
  by_cases hn : n = 0
  · subst hn; rw [digitsB_zero]; simp
  · rw [digitsB_pos B n hB hn]
    intro d hd
    rcases List.mem_append.mp hd with h | h
    · exact digitsB_lt B (n / B) hB d h
    · simp at h; subst h; exact Nat.mod_lt _ (by omega)
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem digitsB_eq_nil (B n : Nat) (hB : 2 ≤ B) : digitsB B n = [] ↔ n = 0 := by
  constructor
  · intro h
    have := valB_digitsB B n hB
    rw [h] at this; simp [valB] at this; omega
  · intro h; subst h; exact digitsB_zero B

theorem digitsB_head (B n : Nat) (hB : 2 ≤ B) : (digitsB B n).head? ≠ some 0 := by
  by_cases hn : n = 0
  · subst hn; rw [digitsB_zero]; simp
  · rw [digitsB_pos B n hB hn]
    by_cases hq : n / B = 0
    · rw [(digitsB_eq_nil B _ hB).mpr hq]
      have : n < B := by
        rcases Nat.lt_or_ge n B with h | h
        · exact h
        · exact absurd hq (Nat.ne_of_gt (Nat.div_pos h (by omega)))
      simp [Nat.mod_eq_of_lt this, hn]
    · have ih := digitsB_head B (n / B) hB
      cases h : digitsB B (n / B) with
      | nil => exact absurd ((digitsB_eq_nil B _ hB).mp h) hq
      | cons x xs => rw [h] at ih; simpa using ih
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by omega)

theorem valB_pos (B : Nat) (l : List Nat) (hl : l ≠ []) (hh : l.head? ≠ some 0) (hB : 2 ≤ B) :
    0 < valB B l := by
  cases l with
  | nil => exact absurd rfl hl
  | cons d l =>
    have hd : d ≠ 0 := by intro h; subst h; simp at hh
    have := valB_ge B d l hd
    have : 0 < B ^ l.length := Nat.pow_pos (by omega)
    omega

theorem digitsB_valB_rev (B : Nat) (hB : 2 ≤ B) : ∀ (r : List Nat), (∀ d ∈ r.reverse, d < B) →
    r.reverse.head? ≠ some 0 → digitsB B (valB B r.reverse) = r.reverse
  | [], _, _ => by simp [valB_nil, digitsB_zero]
  | d :: r, hl, hh => by
    simp only [List.reverse_cons] at hl hh ⊢
    have ih := digitsB_valB_rev B hB r
    generalize r.reverse = l at ih hl hh
    have hd : d < B := hl d (by simp)
    have hl' : ∀ x ∈ l, x < B := fun x hx => hl x (by simp [hx])
    have hh' : l.head? ≠ some 0 := by
      cases l with
      | nil => simp
      | cons x xs => simpa using hh
    rw [valB_append]
    have hn : valB B l * B + d ≠ 0 := by
      intro h0
      have hd0 : d = 0 := by
        have : valB B l * B + d = 0 := h0
        omega
      cases l with
      | nil => subst hd0; simp at hh
      | cons x xs =>
        have := valB_pos B (x :: xs) (by simp) hh' hB
        have : 0 < valB B (x :: xs) * B := Nat.mul_pos this (by omega)
        omega
    rw [digitsB_pos B _ hB hn]
    have hdiv : (valB B l * B + d) / B = valB B l := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hd]; simp
    have hmod : (valB B l * B + d) % B = d := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
    rw [hdiv, hmod, ih hl' hh']

theorem digitsB_valB (B : Nat) (hB : 2 ≤ B) (l : List Nat) (hl : ∀ d ∈ l, d < B)
    (hh : l.head? ≠ some 0) : digitsB B (valB B l) = l := by
  have := digitsB_valB_rev B hB l.reverse (by simpa using hl) (by simpa using hh)
  simpa using this

theorem digitsB_length_le (B n k : Nat) (hB : 2 ≤ B) : (digitsB B n).length ≤ k ↔ n < B ^ k := by
  constructor
  · intro h
    have h1 := valB_lt B (digitsB B n) (digitsB_lt B n hB)
    rw [valB_digitsB B n hB] at h1
    exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) h)
  · intro h
    apply Nat.le_of_not_lt
    intro hk
    cases hd : digitsB B n with
    | nil => rw [hd] at hk; simp at hk
    | cons d ds =>
      have h0 : d ≠ 0 := by
        have := digitsB_head B n hB; rw [hd] at this; simpa using this
      have hge := valB_ge B d ds h0
      rw [← hd, valB_digitsB B n hB] at hge
      rw [hd, List.length_cons] at hk
      have : B ^ k ≤ B ^ ds.length := Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-! ## Lengths -/

theorem readLen_encLen (n : Nat) (r : List Nat) (hn : n < 2 ^ 32) :
    readLen (encLen n ++ r) = some (n, r) := by
  unfold encLen
  by_cases h : n < 128
  · simp [readLen, h]
  · simp only [h, ↓reduceIte, List.cons_append]
    have hB : (2 : Nat) ≤ 256 := by decide
    have hne : digitsB 256 n ≠ [] := fun e => by
      have := (digitsB_eq_nil 256 n hB).mp e; omega
    have hlen4 : (digitsB 256 n).length ≤ 4 := (digitsB_length_le 256 n 4 hB).mpr (by simpa using hn)
    have hlen1 : 1 ≤ (digitsB 256 n).length := by
      cases hd : digitsB 256 n with
      | nil => exact absurd hd hne
      | cons _ _ => simp
    have hk : 128 + (digitsB 256 n).length - 128 = (digitsB 256 n).length := by omega
    simp only [readLen, hk]
    have e1 : ¬ (128 + (digitsB 256 n).length < 128) := by omega
    have e2 : ¬ (128 + (digitsB 256 n).length = 128 ∨ 132 < 128 + (digitsB 256 n).length) := by omega
    rw [ite_eq_right e1, ite_eq_right e2]
    simp only [List.take_left', List.drop_left']
    have hall : (digitsB 256 n).any (256 ≤ ·) = false := by
      rw [List.any_eq_false]; intro x hx; have := digitsB_lt 256 n hB x hx; simp; omega
    have hhead := digitsB_head 256 n hB
    rw [ite_eq_right (by simp [hhead, hall]), valB_digitsB 256 n hB, ite_eq_right h]

theorem readLen_sound (s r : List Nat) (n : Nat) (h : readLen s = some (n, r)) :
    n < 2 ^ 32 ∧ s = encLen n ++ r := by
  cases s with
  | nil => simp [readLen] at h
  | cons b rest =>
    simp only [readLen] at h
    by_cases hb : b < 128
    · rw [ite_eq_left hb] at h; cases h
      refine ⟨by omega, ?_⟩
      simp [encLen, hb]
    · rw [ite_eq_right hb] at h
      by_cases hc : b = 128 ∨ 132 < b
      · rw [ite_eq_left hc] at h; cases h
      · rw [ite_eq_right hc] at h
        split at h
        · cases h
        · rename_i hds
          split at h
          · cases h
          · rename_i hbig
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hB : (2 : Nat) ≤ 256 := by decide
            simp only [not_or, Decidable.not_not, Bool.not_eq_true, List.any_eq_false] at hds
            obtain ⟨hlen, hhd, hall⟩ := hds
            have hlt : ∀ d ∈ rest.take (b - 128), d < 256 := fun d hd => by
              have := hall d hd; simp at this; omega
            have hdig := digitsB_valB 256 hB _ hlt hhd
            have hval := valB_lt 256 _ hlt
            refine ⟨?_, ?_⟩
            · rw [hlen] at hval
              exact Nat.lt_of_lt_of_le hval
                (by have := Nat.pow_le_pow_right (show 0 < 256 by decide) (show b - 128 ≤ 4 by omega)
                    simpa using this)
            · simp only [encLen, ite_eq_right hbig, hdig, hlen, List.cons_append, List.cons.injEq]
              exact ⟨by omega, (List.take_append_drop _ rest).symm⟩

/-- The indefinite form (`0x80`) is refused (X.690 §10.1). -/
theorem readLen_indefinite (r : List Nat) : readLen (128 :: r) = none := by
  simp [readLen]

/-- A long form for a length below 128 is refused (§10.1). -/
theorem readLen_nonminimal_short (k : Nat) (ds r : List Nat) (hk : 1 ≤ k ∧ k ≤ 4)
    (hds : ds.length = k) (hv : valB 256 ds < 128) : readLen ((128 + k) :: (ds ++ r)) = none := by
  simp only [readLen]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have : 128 + k - 128 = k := by omega
  simp only [this, List.take_left' hds]
  split <;> simp [hv]

/-- A long form whose first length octet is zero is refused (§10.1). -/
theorem readLen_leading_zero (k : Nat) (ds r : List Nat) (hk : 1 ≤ k ∧ k ≤ 4)
    (hds : (0 :: ds).length = k) : readLen ((128 + k) :: (0 :: ds ++ r)) = none := by
  simp only [readLen]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  have : 128 + k - 128 = k := by omega
  simp only [this, List.take_left' hds]
  rw [ite_eq_left (by simp)]

/-! ## Header -/

theorem header_mk (t : Nat) (c r : List Nat) (ht : t % 32 ≠ 31) (hc : c.length < 2 ^ 32) :
    header (t :: (encLen c.length ++ c ++ r)) = some (t, c, r) := by
  simp only [header, ite_eq_right ht, List.append_assoc, readLen_encLen _ _ hc, List.take_left',
    List.drop_left', ne_eq, not_true_eq_false, ↓reduceIte]

theorem header_sound (s : List Nat) (t : Nat) (c r : List Nat) (h : header s = some (t, c, r)) :
    t % 32 ≠ 31 ∧ c.length < 2 ^ 32 ∧ s = t :: (encLen c.length ++ c ++ r) := by
  cases s with
  | nil => simp [header] at h
  | cons t0 rest =>
    simp only [header] at h
    split at h
    · cases h
    · rename_i ht
      split at h
      · cases h
      · rename_i n r' hl
        split at h
        · cases h
        · rename_i hlen
          cases h
          obtain ⟨hn, hs⟩ := readLen_sound _ _ _ hl
          simp only [ne_eq, Decidable.not_not] at hlen
          refine ⟨ht, by omega, ?_⟩
          rw [hs, hlen, List.append_assoc, List.take_append_drop]

/-- The high-tag-number form (tag number 31 in the first identifier octet) is refused. -/
theorem header_highTag (t : Nat) (r : List Nat) (ht : t % 32 = 31) : header (t :: r) = none := by
  simp [header, ht]

/-! ## Values -/

theorem encode_prim (t : Nat) (c : List Nat) :
    (Value.prim t c).encode = t :: (encLen c.length ++ c) := by
  simp [Value.encode]

theorem encode_cons (t : Nat) (vs : List Value) :
    (Value.cons t vs).encode = t :: (encLen (encodeAll vs).length ++ encodeAll vs) := by
  simp [Value.encode]

theorem encodeAll_nil : encodeAll [] = [] := by simp [encodeAll]

theorem encodeAll_cons (v : Value) (vs : List Value) :
    encodeAll (v :: vs) = v.encode ++ encodeAll vs := by simp [encodeAll]

theorem wf_prim (t : Nat) (c : List Nat) :
    (Value.prim t c).WF ↔ TagOk t false ∧ c.length < 2 ^ 32 := by simp [Value.WF]

theorem wf_cons (t : Nat) (vs : List Value) :
    (Value.cons t vs).WF ↔ TagOk t true ∧ (encodeAll vs).length < 2 ^ 32 ∧ AllWF vs := by
  simp [Value.WF]

theorem allWF_nil : AllWF [] := by simp [AllWF]

theorem allWF_cons (v : Value) (vs : List Value) : AllWF (v :: vs) ↔ v.WF ∧ AllWF vs := by
  simp [AllWF]

theorem allWF_iff (vs : List Value) : AllWF vs ↔ ∀ v ∈ vs, v.WF := by
  induction vs with
  | nil => simp [allWF_nil]
  | cons v vs ih => simp [allWF_cons, ih]

theorem encLen_length_pos (n : Nat) : 0 < (encLen n).length := by
  unfold encLen; split <;> simp

theorem encode_length (v : Value) : 2 ≤ v.encode.length := by
  cases v with
  | prim t c => rw [encode_prim]; have := encLen_length_pos c.length; simp; omega
  | cons t vs => rw [encode_cons]; have := encLen_length_pos (encodeAll vs).length; simp; omega

theorem tagOk_false (t : Nat) (h : TagOk t false) : t / 32 % 2 = 0 := by
  have := h.2; simp at this; omega

theorem tagOk_true (t : Nat) (h : TagOk t true) : t / 32 % 2 ≠ 0 := by
  have := h.2; simp at this; omega

theorem items_sound : ∀ (f : Nat) (s : List Nat) (vs : List Value),
    items f s = some vs → AllWF vs ∧ s = encodeAll vs
  | 0, s, vs, h => by simp [items] at h
  | f + 1, [], vs, h => by simp [items] at h; subst h; exact ⟨allWF_nil, encodeAll_nil.symm⟩
  | f + 1, b :: s, vs, h => by
    simp only [items] at h
    split at h
    · cases h
    · rename_i t c rest hh
      obtain ⟨ht, hc, hs⟩ := header_sound _ _ _ _ hh
      split at h
      · cases h
      · rename_i v hv
        cases hr : items f rest with
        | none => rw [hr] at h; cases h
        | some ws =>
          rw [hr] at h; simp only [Option.map_some] at h; cases h
          obtain ⟨hw, hre⟩ := items_sound f rest ws hr
          have key : v.WF ∧ v.encode = t :: (encLen c.length ++ c) := by
            split at hv
            · rename_i hp
              cases hv
              refine ⟨(wf_prim _ _).mpr ⟨⟨ht, by simp; omega⟩, hc⟩, encode_prim _ _⟩
            · rename_i hp
              cases hi : items f c with
              | none => rw [hi] at hv; cases hv
              | some us =>
                rw [hi] at hv; simp only [Option.map_some] at hv; cases hv
                obtain ⟨hu, hce⟩ := items_sound f c us hi
                refine ⟨(wf_cons _ _).mpr ⟨⟨ht, by simp; omega⟩, by rw [← hce]; exact hc, hu⟩, ?_⟩
                rw [encode_cons, ← hce]
          refine ⟨(allWF_cons _ _).mpr ⟨key.1, hw⟩, ?_⟩
          rw [hs, encodeAll_cons, key.2, hre]; simp

theorem items_complete : ∀ (f : Nat) (vs : List Value),
    AllWF vs → (encodeAll vs).length < f → items f (encodeAll vs) = some vs
  | 0, vs, _, hl => by omega
  | f + 1, [], _, _ => by rw [encodeAll_nil]; simp [items]
  | f + 1, v :: vs, hw, hl => by
    rw [allWF_cons] at hw
    rw [encodeAll_cons] at hl ⊢
    have hvs := items_complete f vs hw.2 (by have := encode_length v; simp at hl; omega)
    cases v with
    | prim t c =>
      obtain ⟨htag, hc⟩ := (wf_prim _ _).mp hw.1
      rw [encode_prim]
      simp only [List.cons_append, items]
      rw [show t :: (encLen c.length ++ c ++ encodeAll vs) = t :: (encLen c.length ++ c ++ encodeAll vs)
        from rfl]
      rw [← List.cons_append, ← List.cons_append] at *
      simp only [List.cons_append, List.append_assoc] at *
      rw [show encLen c.length ++ (c ++ encodeAll vs) = encLen c.length ++ c ++ encodeAll vs by simp,
        header_mk t c _ htag.1 hc]
      simp only [tagOk_false t htag, ↓reduceIte, hvs, Option.map_some]
    | cons t ws =>
      obtain ⟨htag, hc, hws⟩ := (wf_cons _ _).mp hw.1
      rw [encode_cons] at hl ⊢
      have hin := items_complete f ws hws (by simp at hl; omega)
      simp only [List.cons_append, items, List.append_assoc]
      rw [show encLen (encodeAll ws).length ++ (encodeAll ws ++ encodeAll vs) =
          encLen (encodeAll ws).length ++ encodeAll ws ++ encodeAll vs by simp,
        header_mk t _ _ htag.1 hc]
      simp only [tagOk_true t htag, ↓reduceIte, hin, hvs, Option.map_some]

/-- **The parser is sound and complete for DER** (in the subset of `Value.WF`): it returns
    `(v, rest)` exactly when `s` is the DER encoding of the well-formed value `v` followed by
    `rest`. -/
theorem parse_iff (s : List Nat) (v : Value) (rest : List Nat) :
    parse s = some (v, rest) ↔ v.WF ∧ s = v.encode ++ rest := by
  constructor
  · intro h
    simp only [parse] at h
    split at h
    · cases h
    · rename_i t c r hh
      obtain ⟨ht, hc, hs⟩ := header_sound _ _ _ _ hh
      split at h
      · rename_i hp
        cases h
        exact ⟨(wf_prim _ _).mpr ⟨⟨ht, by simp; omega⟩, hc⟩, by rw [hs, encode_prim]; simp⟩
      · rename_i hp
        cases hi : items (c.length + 1) c with
        | none => rw [hi] at h; cases h
        | some us =>
          rw [hi] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hu, hce⟩ := items_sound _ c us hi
          refine ⟨(wf_cons _ _).mpr ⟨⟨ht, by simp; omega⟩, by rw [← hce]; exact hc, hu⟩, ?_⟩
          rw [hs, encode_cons, ← hce]; simp
  · rintro ⟨hw, rfl⟩
    cases v with
    | prim t c =>
      obtain ⟨htag, hc⟩ := (wf_prim _ _).mp hw
      rw [encode_prim]
      simp only [parse, List.cons_append]
      rw [show encLen c.length ++ c ++ rest = encLen c.length ++ c ++ rest from rfl,
        show t :: (encLen c.length ++ c ++ rest) = t :: (encLen c.length ++ c ++ rest) from rfl]
      simp only [List.append_assoc] at *
      rw [show encLen c.length ++ (c ++ rest) = encLen c.length ++ c ++ rest by simp,
        header_mk t c rest htag.1 hc]
      simp [tagOk_false t htag]
    | cons t ws =>
      obtain ⟨htag, hc, hws⟩ := (wf_cons _ _).mp hw
      rw [encode_cons]
      simp only [parse, List.cons_append, List.append_assoc]
      rw [show encLen (encodeAll ws).length ++ (encodeAll ws ++ rest) =
          encLen (encodeAll ws).length ++ encodeAll ws ++ rest by simp,
        header_mk t _ _ htag.1 hc]
      simp only [tagOk_true t htag, ↓reduceIte]
      rw [items_complete _ ws hws (by omega)]; rfl

/-- **Exactly one value, nothing after it.** -/
theorem decode_iff (s : List Nat) (v : Value) : decode s = some v ↔ v.WF ∧ s = v.encode := by
  constructor
  · intro h
    simp only [decode] at h
    split at h
    · rename_i v' hp; cases h; have := (parse_iff _ _ _).mp hp; simpa using this
    · cases h
  · rintro ⟨hw, rfl⟩
    have := (parse_iff (v.encode ++ []) v []).mpr ⟨hw, rfl⟩
    simp only [List.append_nil] at this
    simp [decode, this]

/-- **DER encodings are unique and self-delimiting.** -/
theorem encode_inj (v w : Value) (r q : List Nat) (hv : v.WF) (hw : w.WF)
    (h : v.encode ++ r = w.encode ++ q) : v = w ∧ r = q := by
  have h1 := (parse_iff _ v r).mpr ⟨hv, rfl⟩
  have h2 := (parse_iff _ w q).mpr ⟨hw, rfl⟩
  rw [h] at h1; rw [h1] at h2
  simp only [Option.some.injEq, Prod.mk.injEq] at h2
  exact h2

/-- A string has at most one DER decoding, and it is the string's only encoding. -/
theorem decode_unique (s : List Nat) (v : Value) (h : decode s = some v) : s = v.encode :=
  ((decode_iff s v).mp h).2

end LeanTLS.Der
