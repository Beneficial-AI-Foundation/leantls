import LeanTLS.Pem
import LeanTLS.Spec.PemSpec
/-!
# The PEM / base64 decoder accepts exactly the encodings of the specification

* `decode_iff`: `Pem.decode s = some b ↔ s = Spec.Pem.encode b` (RFC 4648 §4, canonical, padded).
* `bodyOf_iff`: the body lines of a block are accepted iff they are the 64-character lines of
  the base64 encoding of non-empty contents (RFC 7468 §3).
* `parseLines_iff`: a list of lines parses to `bs` iff it is the concatenation of the lines of
  well-formed pieces (text lines without `-----`, blocks) whose blocks are `bs`, in order.
* `parse_iff`, `splitLF_spec`, `stripCR_spec`: the same for the bytes of a file, whose lines are
  separated by LF with an optional CR before it.
-/
namespace LeanTLS.Spec.Pem
open LeanTLS.Pem

/-! ## Base64 characters -/


theorem alphabet_eq : alphabet = [65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80,
    81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107,
    108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 48, 49, 50, 51, 52,
    53, 54, 55, 56, 57, 43, 47] := by decide +kernel

theorem val_enc_fin : ∀ i : Fin 64, val (enc i.val) = some i.val := by
  decide +kernel

theorem val_enc (n : Nat) (h : n < 64) : val (enc n) = some n := val_enc_fin ⟨n, h⟩

def valOk (c : UInt8) : Bool :=
  match val c with
  | some n => decide (n < 64) && enc n == c
  | none => true

theorem val_some_fin : ∀ i : Fin 256, valOk (UInt8.ofNat i.val) = true := by
  decide +kernel

theorem val_some (c : UInt8) (n : Nat) (h : val c = some n) : n < 64 ∧ enc n = c := by
  have := val_some_fin ⟨c.toNat, c.toNat_lt⟩
  simp only [UInt8.ofNat_toNat, valOk, h, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
  exact this

theorem val_pad : val 61 = none := by decide

theorem enc_ne_pad (n : Nat) (h : n < 64) : enc n ≠ 61 := by
  intro e; have := val_enc n h; rw [e, val_pad] at this; cases this

theorem enc_ne_dash (n : Nat) : enc n ≠ 45 := by
  by_cases h : n < 64
  · have : ∀ i : Fin 64, enc i.val ≠ 45 := by unfold enc; rw [alphabet_eq]; decide
    exact this ⟨n, h⟩
  · unfold enc
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [alphabet_eq]; simp; omega)]
    decide

theorem byte_toNat (n : Nat) : (byte n).toNat = n % 256 := by
  simp [byte]

theorem byte_eq (x : UInt8) (n : Nat) (h : n = x.toNat) : byte n = x := by
  apply UInt8.toNat_inj.mp
  rw [byte_toNat, h]; exact Nat.mod_eq_of_lt x.toNat_lt

/-! ## Base64 decoding -/

theorem encode_eq_nil (b : List UInt8) : encode b = [] ↔ b = [] := by
  match b with
  | [] => simp [encode]
  | [_] => simp [encode]
  | [_, _] => simp [encode]
  | _ :: _ :: _ :: _ => simp [encode]

theorem quad_enc (x y z : UInt8) :
    quad (enc (x.toNat / 4)) (enc (x.toNat % 4 * 16 + y.toNat / 16))
      (enc (y.toNat % 16 * 4 + z.toNat / 64)) (enc (z.toNat % 64)) = some [x, y, z] := by
  have hx := x.toNat_lt; have hy := y.toNat_lt; have hz := z.toNat_lt
  unfold quad
  rw [val_enc _ (by omega), val_enc _ (by omega), val_enc _ (by omega), val_enc _ (by omega)]
  simp only [Option.some.injEq, List.cons.injEq, and_true]
  refine ⟨byte_eq _ _ (by omega), byte_eq _ _ (by omega), byte_eq _ _ (by omega)⟩

theorem encode_three (x y z : UInt8) (r : List UInt8) :
    encode (x :: y :: z :: r) = enc (x.toNat / 4) :: enc (x.toNat % 4 * 16 + y.toNat / 16) ::
      enc (y.toNat % 16 * 4 + z.toNat / 64) :: enc (z.toNat % 64) :: encode r := by
  simp [encode]

theorem decode_encode : ∀ b : List UInt8, decode (encode b) = some b
  | [] => rfl
  | [x] => by
    have hx := x.toNat_lt
    have h1 := val_enc (x.toNat / 4) (by omega)
    have h2 := val_enc (x.toNat % 4 * 16) (by omega)
    have e : x.toNat % 4 * 16 % 16 = 0 := by omega
    simp [encode, decode, lastQuad, pad, h1, h2, e]
    all_goals exact byte_eq _ _ (by omega)
  | [x, y] => by
    have hx := x.toNat_lt; have hy := y.toNat_lt
    have h1 := val_enc (x.toNat / 4) (by omega)
    have h2 := val_enc (x.toNat % 4 * 16 + y.toNat / 16) (by omega)
    have h3 := val_enc (y.toNat % 16 * 4) (by omega)
    have n3 := enc_ne_pad (y.toNat % 16 * 4) (by omega)
    have e : y.toNat % 16 * 4 % 4 = 0 := by omega
    have b1 : byte (x.toNat / 4 * 4 + (x.toNat % 4 * 16 + y.toNat / 16) / 16) = x :=
      byte_eq _ _ (by omega)
    simp [encode, decode, lastQuad, pad, h1, h2, h3, n3, e, b1]
    all_goals exact byte_eq _ _ (by omega)
  | x :: y :: z :: r => by
    have hx := x.toNat_lt; have hy := y.toNat_lt; have hz := z.toNat_lt
    have h1 := val_enc (x.toNat / 4) (by omega)
    have h2 := val_enc (x.toNat % 4 * 16 + y.toNat / 16) (by omega)
    have h3 := val_enc (y.toNat % 16 * 4 + z.toNat / 64) (by omega)
    have n3 := enc_ne_pad (y.toNat % 16 * 4 + z.toNat / 64) (by omega)
    have n4 := enc_ne_pad (z.toNat % 64) (by omega)
    rw [encode_three]
    by_cases hr : r = []
    · subst hr
      simp [encode, decode, lastQuad, h1, h2, h3, n3, n4, quad_enc]
    · simp only [decode]
      rw [if_neg (mt (encode_eq_nil r).mp hr), quad_enc, decode_encode r]
      rfl

theorem quad_sound (a b c d : UInt8) (o : List UInt8) (h : quad a b c d = some o) :
    ∃ x y z, o = [x, y, z] ∧ enc (x.toNat / 4) = a ∧ enc (x.toNat % 4 * 16 + y.toNat / 16) = b ∧
      enc (y.toNat % 16 * 4 + z.toNat / 64) = c ∧ enc (z.toNat % 64) = d := by
  unfold quad at h
  split at h
  · rename_i va vb vc vd ha hb hc hd
    cases h
    obtain ⟨la, rfl⟩ := val_some _ _ ha
    obtain ⟨lb, rfl⟩ := val_some _ _ hb
    obtain ⟨lc, rfl⟩ := val_some _ _ hc
    obtain ⟨ld, rfl⟩ := val_some _ _ hd
    refine ⟨_, _, _, rfl, ?_, ?_, ?_, ?_⟩ <;> simp only [byte_toNat] <;> congr 1 <;> omega
  · cases h

theorem lastQuad_sound (a b c d : UInt8) (o : List UInt8) (h : lastQuad a b c d = some o) :
    encode o = [a, b, c, d] := by
  unfold lastQuad at h
  split at h
  · rename_i va vb ha hb
    obtain ⟨la, rfl⟩ := val_some _ _ ha
    obtain ⟨lb, rfl⟩ := val_some _ _ hb
    split at h
    · rename_i hc
      split at h
      · rename_i hd
        cases h
        simp only [encode, pad, byte_toNat, List.cons.injEq, hc, hd.1, and_true]
        constructor <;> congr 1 <;> omega
      · cases h
    · rename_i hc
      split at h
      · cases h
      · rename_i vc hvc
        obtain ⟨lc, rfl⟩ := val_some _ _ hvc
        split at h
        · rename_i hd
          split at h
          · rename_i hz
            cases h
            simp only [encode, pad, byte_toNat, List.cons.injEq, hd, and_true]
            refine ⟨?_, ?_, ?_⟩ <;> congr 1 <;> omega
          · cases h
        · obtain ⟨x, y, z, rfl, h1, h2, h3, h4⟩ := quad_sound _ _ _ _ _ h
          rw [encode_three, h1, h2, h3, h4]; rfl
  · cases h

theorem decode_sound : ∀ (s o : List UInt8), decode s = some o → s = encode o
  | a :: b :: c :: d :: r, o, h => by
    simp only [decode] at h
    by_cases hr : r = []
    · subst hr; rw [if_pos rfl] at h; exact (lastQuad_sound _ _ _ _ _ h).symm
    · rw [if_neg hr] at h
      cases hq : quad a b c d with
      | none => rw [hq] at h; cases h
      | some x =>
        cases hd : decode r with
        | none => rw [hq, hd] at h; cases h
        | some y =>
          rw [hq, hd] at h; cases h
          obtain ⟨x1, x2, x3, rfl, h1, h2, h3, h4⟩ := quad_sound _ _ _ _ _ hq
          rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append, encode_three,
            h1, h2, h3, h4, ← decode_sound r y hd]
  | [], o, h => by simp [decode] at h; subst h; rfl
  | [_], o, h => by simp [decode] at h
  | [_, _], o, h => by simp [decode] at h
  | [_, _, _], o, h => by simp [decode] at h

/-- **Base64 (RFC 4648 §4)**: the decoder accepts exactly the canonical padded encodings. -/
theorem decode_iff (s b : List UInt8) : decode s = some b ↔ s = encode b :=
  ⟨decode_sound s b, fun h => h ▸ decode_encode b⟩

theorem mem_encode (b : List UInt8) (x : UInt8) (h : x ∈ encode b) : x ≠ 45 := by
  match b with
  | [] => simp [encode] at h
  | [_] =>
    simp only [encode, pad, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact enc_ne_dash _ | decide
  | [_, _] =>
    simp only [encode, pad, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> first | exact enc_ne_dash _ | decide
  | _ :: _ :: _ :: r =>
    rw [encode_three] at h
    simp only [List.mem_cons] at h
    rcases h with rfl | rfl | rfl | rfl | h
    all_goals first | exact enc_ne_dash _ | exact mem_encode r x h

/-! ## Body lines -/

theorem chunks64_nil : chunks64 ([] : List UInt8) = [] := by
  rw [chunks64]; simp

theorem chunks64_ne (l : List UInt8) (h : l ≠ []) :
    chunks64 l = l.take 64 :: chunks64 (l.drop 64) := by
  rw [chunks64, if_neg h]

theorem chunks64_eq_nil (l : List UInt8) : chunks64 l = [] ↔ l = [] := by
  by_cases h : l = []
  · subst h; simp [chunks64_nil]
  · rw [chunks64_ne l h]; simp [h]

theorem chunks64_spec : ∀ (n : Nat) (l : List UInt8), l.length ≤ n →
    (chunks64 l).flatten = l ∧ ∀ c ∈ chunks64 l, ∀ x ∈ c, x ∈ l
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [chunks64_nil]
  | n + 1, l, h => by
    by_cases hl : l = []
    · subst hl; simp [chunks64_nil]
    · have hp : 0 < l.length := List.length_pos_iff.mpr hl
      obtain ⟨ih1, ih2⟩ := chunks64_spec n (l.drop 64) (by simp; omega)
      rw [chunks64_ne l hl]
      refine ⟨by simp [ih1], ?_⟩
      intro c hc x hx
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact List.mem_of_mem_take hx
      · exact List.mem_of_mem_drop (ih2 c hc x hx)

theorem flatten_chunks64 (l : List UInt8) : (chunks64 l).flatten = l :=
  (chunks64_spec l.length l (Nat.le_refl _)).1

theorem mem_chunks64 (l c : List UInt8) (hc : c ∈ chunks64 l) (x : UInt8) (hx : x ∈ c) : x ∈ l :=
  (chunks64_spec l.length l (Nat.le_refl _)).2 c hc x hx

theorem chunks64_append (l g : List UInt8) (hl : l.length = 64) :
    chunks64 (l ++ g) = l :: chunks64 g := by
  have : l ++ g ≠ [] := by
    intro h; rw [List.append_eq_nil_iff] at h; rw [h.1] at hl; simp at hl
  rw [chunks64_ne _ this, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega),
    List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append]

theorem linesOk_iff : ∀ ls : List (List UInt8),
    linesOk ls = true ↔ ls.flatten ≠ [] ∧ ls = chunks64 ls.flatten
  | [] => by simp [linesOk]
  | [l] => by
    simp only [linesOk, List.flatten_cons, List.flatten_nil, List.append_nil, Bool.and_eq_true,
      decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      have hl : l ≠ [] := List.ne_nil_of_length_pos h1
      refine ⟨hl, ?_⟩
      rw [chunks64_ne l hl, List.take_of_length_le h2, (List.drop_eq_nil_iff).mpr h2, chunks64_nil]
    · rintro ⟨hl, h⟩
      rw [chunks64_ne l hl] at h
      simp only [List.cons.injEq] at h
      have hd := (chunks64_eq_nil _).mp h.2.symm
      exact ⟨List.length_pos_iff.mpr hl, List.drop_eq_nil_iff.mp hd⟩
  | l :: m :: r => by
    have ih := linesOk_iff (m :: r)
    show (l.length == 64 && linesOk (m :: r)) = true ↔ _
    rw [Bool.and_eq_true, beq_iff_eq, ih]
    simp only [List.flatten_cons]
    constructor
    · rintro ⟨h64, hne, heq⟩
      refine ⟨?_, ?_⟩
      · intro h; rw [List.append_eq_nil_iff] at h; rw [h.1] at h64; simp at h64
      · rw [chunks64_append _ _ h64, ← heq]
    · rintro ⟨hne, h⟩
      rw [chunks64_ne _ hne] at h
      simp only [List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have hdne : (l ++ (m ++ r.flatten)).drop 64 ≠ [] := by
        intro e; rw [e, chunks64_nil] at h2; cases h2
      have hlen : 64 < (l ++ (m ++ r.flatten)).length := by
        have := mt List.drop_eq_nil_iff.mpr hdne; omega
      have h64 : l.length = 64 := by rw [h1, List.length_take]; omega
      rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega),
        List.nil_append] at h2
      refine ⟨h64, ?_, h2⟩
      intro e; rw [e, chunks64_nil] at h2; cases h2

/-- **Block body (RFC 7468 §3)**: accepted iff it is the base64 of non-empty contents in lines of
64 characters, the last one 1..64. -/
theorem bodyOf_iff (ls : List (List UInt8)) (b : List UInt8) :
    bodyOf ls = some b ↔ b ≠ [] ∧ ls = chunks64 (encode b) := by
  unfold bodyOf
  constructor
  · intro h
    split at h
    · rename_i hok
      obtain ⟨hne, heq⟩ := (linesOk_iff ls).mp hok
      have he := (decode_iff _ _).mp h
      refine ⟨?_, by rw [← he]; exact heq⟩
      rintro rfl; exact hne (by rw [he]; rfl)
    · cases h
  · rintro ⟨hb, rfl⟩
    rw [flatten_chunks64]
    have hok : linesOk (chunks64 (encode b)) = true := by
      rw [linesOk_iff, flatten_chunks64]
      exact ⟨mt (encode_eq_nil b).mp hb, rfl⟩
    rw [if_pos hok, decode_encode]

/-! ## Boundary lines -/

theorem hasDashes_iff : ∀ l : List UInt8, hasDashes l = true ↔ dashes <:+: l
  | [] => by simp [hasDashes, dashes]
  | c :: r => by
    simp only [hasDashes, Bool.or_eq_true, List.isPrefixOf_iff_prefix, hasDashes_iff r,
      List.infix_cons_iff (l₁ := dashes)]
    rfl

theorem isLabelChar_iff (c : UInt8) : isLabelChar c = true ↔ LabelChar c := by
  simp [isLabelChar, LabelChar]

theorem noSepPair_iff : ∀ l : List UInt8,
    noSepPair l = true ↔ ∀ a b, [a, b] <:+: l → LabelChar a ∨ LabelChar b
  | [] => by simp [noSepPair]
  | [c] => by
    simp only [noSepPair, true_iff]
    intro a b h; have := h.length_le; simp at this
  | a :: b :: r => by
    simp only [noSepPair, Bool.and_eq_true, Bool.or_eq_true, isLabelChar_iff, noSepPair_iff (b :: r)]
    constructor
    · rintro ⟨h1, h2⟩ x y h
      rcases List.infix_cons_iff.mp h with h | h
      · obtain ⟨t, ht⟩ := h
        simp only [List.cons_append, List.nil_append, List.cons.injEq] at ht
        obtain ⟨rfl, rfl, -⟩ := ht
        exact h1
      · exact h2 x y h
    · intro h
      refine ⟨h a b ?_, fun x y hx => h x y (List.infix_cons hx)⟩
      exact List.IsPrefix.isInfix ⟨r, rfl⟩

theorem option_all_iff (p : UInt8 → Bool) (o : Option UInt8) :
    o.all p = true ↔ ∀ c, o = some c → p c = true := by
  cases o <;> simp

theorem labelOk_iff (lab : List UInt8) : labelOk lab = true ↔ LabelWF lab := by
  simp only [labelOk, LabelWF, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    option_all_iff, isLabelChar_iff, noSepPair_iff, and_assoc]

def beginPre : List UInt8 := [45, 45, 45, 45, 45, 66, 69, 71, 73, 78, 32]

theorem beginLine_eq (lab : List UInt8) : beginLine lab = beginPre ++ (lab ++ dashes) := by
  simp [beginLine, beginPre, dashes]

theorem endLine_eq (lab : List UInt8) : LeanTLS.Pem.endLine lab = Spec.Pem.endLine lab := by
  simp [LeanTLS.Pem.endLine, Spec.Pem.endLine, dashes]

theorem beginLabel_iff (l lab : List UInt8) :
    beginLabel? l = some lab ↔ l = beginLine lab ∧ LabelWF lab := by
  rw [beginLine_eq, ← labelOk_iff]
  constructor
  · intro h
    unfold beginLabel? at h
    split at h
    · rename_i rest
      split at h
      · rename_i rlab hr
        split at h
        · rename_i hok
          cases h
          refine ⟨?_, hok⟩
          have : rest = rlab.reverse ++ dashes := by
            have := congrArg List.reverse hr
            simp only [List.reverse_reverse] at this
            rw [this]; simp [dashes]
          rw [this]; rfl
        · cases h
      · cases h
    · cases h
  · rintro ⟨rfl, hok⟩
    simp only [beginPre, dashes, beginLabel?, List.cons_append, List.nil_append,
      List.reverse_append, List.reverse_cons, List.reverse_nil]
    simp [List.reverse_reverse, hok]

theorem takeBody_app (lab : List UInt8) (r : List (List UInt8)) :
    ∀ a : List (List UInt8), LeanTLS.Pem.endLine lab ∉ a →
      takeBody lab (a ++ LeanTLS.Pem.endLine lab :: r) = some (a, r)
  | [], _ => by simp [takeBody]
  | x :: a, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [List.cons_append, takeBody, if_neg (Ne.symm h.1), takeBody_app lab r a h.2,
      Option.map_some]

theorem takeBody_sound (lab : List UInt8) :
    ∀ (ls a r : List (List UInt8)), takeBody lab ls = some (a, r) →
      ls = a ++ LeanTLS.Pem.endLine lab :: r ∧ LeanTLS.Pem.endLine lab ∉ a
  | [], a, r, h => by simp [takeBody] at h
  | l :: ls, a, r, h => by
    unfold takeBody at h
    split at h
    · rename_i he
      simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      simp [he]
    · rename_i he
      cases hb : takeBody lab ls with
      | none => rw [hb] at h; cases h
      | some p =>
        rw [hb] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨h1, h2⟩ := takeBody_sound lab ls p.1 p.2 hb
        refine ⟨by rw [h1]; rfl, ?_⟩
        simp only [List.mem_cons, not_or]
        exact ⟨Ne.symm he, h2⟩

/-! ## Files -/

theorem dashes_beginLine (lab : List UInt8) : dashes <:+: beginLine lab := by
  rw [beginLine_eq]
  exact List.IsPrefix.isInfix ⟨[66, 69, 71, 73, 78, 32] ++ (lab ++ dashes), by simp [beginPre, dashes]⟩

theorem parseLines_sound : ∀ (n : Nat) (ls : List (List UInt8)), ls.length ≤ n →
    ∀ bs, parseLines ls = some bs →
      ∃ segs : List Seg, (∀ s ∈ segs, s.WF) ∧ ls = segs.flatMap Seg.lines ∧ bs = blocksOf segs
  | n, [], _, bs, h => by
    rw [parseLines] at h; cases h; exact ⟨[], by simp, rfl, rfl⟩
  | 0, _ :: _, hn, _, _ => by simp at hn
  | n + 1, l :: r, hn, bs, h => by
    rw [parseLines] at h
    split at h
    · rename_i lab hlab
      obtain ⟨rfl, hwf⟩ := (beginLabel_iff _ _).mp hlab
      split at h
      · rename_i body r' htb
        obtain ⟨hr, hnot⟩ := takeBody_sound _ _ _ _ htb
        split at h
        · rename_i b bs' hb hp
          cases h
          obtain ⟨hbne, rfl⟩ := (bodyOf_iff _ _).mp hb
          have hlen : r'.length ≤ n := by
            have := congrArg List.length hr; simp at this hn; omega
          obtain ⟨segs, hw, rfl, rfl⟩ := parseLines_sound n r' hlen bs' hp
          refine ⟨.block lab b :: segs, ?_, ?_, rfl⟩
          · intro s hs; simp only [List.mem_cons] at hs
            rcases hs with rfl | hs
            · exact ⟨hwf, hbne⟩
            · exact hw s hs
          · rw [hr, endLine_eq]; simp [Seg.lines]
        · cases h
      · cases h
    · rename_i hnone
      split at h
      · cases h
      · rename_i hd
        obtain ⟨segs, hw, rfl, rfl⟩ := parseLines_sound n r (by simp at hn; omega) bs h
        refine ⟨.text l :: segs, ?_, by simp [Seg.lines], rfl⟩
        intro s hs; simp only [List.mem_cons] at hs
        rcases hs with rfl | hs
        · show ¬ dashes <:+: l
          rw [← hasDashes_iff]; simpa using hd
        · exact hw s hs

theorem parseLines_complete : ∀ segs : List Seg, (∀ s ∈ segs, s.WF) →
    parseLines (segs.flatMap Seg.lines) = some (blocksOf segs)
  | [], _ => by rw [List.flatMap_nil, parseLines]; rfl
  | .text l :: segs, hw => by
    have hl : ¬ dashes <:+: l := hw (.text l) (by simp)
    have ih := parseLines_complete segs (fun s hs => hw s (by simp [hs]))
    have hb : beginLabel? l = none := by
      cases h : beginLabel? l with
      | none => rfl
      | some lab =>
        obtain ⟨rfl, -⟩ := (beginLabel_iff _ _).mp h
        exact absurd (dashes_beginLine lab) hl
    have hd : hasDashes l = false := by
      cases h : hasDashes l
      · rfl
      · exact absurd ((hasDashes_iff l).mp h) hl
    simp only [List.flatMap_cons, Seg.lines, List.cons_append, List.nil_append]
    rw [parseLines]
    simp only [hb, hd, Bool.false_eq_true, ↓reduceIte, ih, blocksOf]
  | .block lab b :: segs, hw => by
    obtain ⟨hlab, hbne⟩ : LabelWF lab ∧ b ≠ [] := hw (.block lab b) (by simp)
    have ih := parseLines_complete segs (fun s hs => hw s (by simp [hs]))
    have hbeg : beginLabel? (beginLine lab) = some lab := (beginLabel_iff _ _).mpr ⟨rfl, hlab⟩
    have hnot : LeanTLS.Pem.endLine lab ∉ chunks64 (encode b) := by
      intro hm
      have : (45 : UInt8) ∈ LeanTLS.Pem.endLine lab := by simp [LeanTLS.Pem.endLine]
      exact mem_encode b 45 (mem_chunks64 _ _ hm 45 this) rfl
    have htb := takeBody_app lab (segs.flatMap Seg.lines) _ hnot
    have hbody : bodyOf (chunks64 (encode b)) = some b := (bodyOf_iff _ _).mpr ⟨hbne, rfl⟩
    have hshape : (Seg.block lab b :: segs).flatMap Seg.lines =
        beginLine lab :: (chunks64 (encode b) ++ LeanTLS.Pem.endLine lab :: segs.flatMap Seg.lines) := by
      simp [Seg.lines, endLine_eq]
    rw [hshape, parseLines]
    simp only [hbeg]
    split
    · rename_i body r' h
      rw [htb] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [hbody, ih, blocksOf]
    · rename_i h; rw [htb] at h; cases h

/-- **PEM lines (RFC 7468)**: the parser accepts a list of lines exactly when it is made of
explanatory text lines without `-----` and well-formed blocks, and returns the blocks, in order. -/
theorem parseLines_iff (ls : List (List UInt8)) (bs : List (List UInt8 × List UInt8)) :
    parseLines ls = some bs ↔
      ∃ segs : List Seg, (∀ s ∈ segs, s.WF) ∧ ls = segs.flatMap Seg.lines ∧ bs = blocksOf segs := by
  constructor
  · exact parseLines_sound ls.length ls (Nat.le_refl _) bs
  · rintro ⟨segs, hw, rfl, rfl⟩
    exact parseLines_complete segs hw

/-! ## Lines of a file -/

/-- First line and the other lines (reference version of `splitLF`). -/
def sp : List UInt8 → List UInt8 × List (List UInt8)
  | [] => ([], [])
  | c :: r => if c = 10 then ([], (sp r).1 :: (sp r).2) else (c :: (sp r).1, (sp r).2)

theorem go_eq : ∀ (s cur : List UInt8) (acc : List (List UInt8)),
    splitLF.go s cur acc = acc.reverse ++ ((cur.reverse ++ (sp s).1) :: (sp s).2)
  | [], cur, acc => by simp [splitLF.go, sp]
  | c :: r, cur, acc => by
    unfold splitLF.go
    by_cases hc : c = 10
    · simp [hc, sp, go_eq r]
    · simp [hc, sp, go_eq r]

theorem splitLF_eq (s : List UInt8) : splitLF s = (sp s).1 :: (sp s).2 := by
  simp [splitLF, go_eq]

theorem joinLF_cons_cons (l m : List UInt8) (ls : List (List UInt8)) :
    joinLF (l :: m :: ls) = l ++ 10 :: joinLF (m :: ls) := rfl

theorem joinLF_head (c : UInt8) (l : List UInt8) (ls : List (List UInt8)) :
    joinLF ((c :: l) :: ls) = c :: joinLF (l :: ls) := by
  cases ls <;> rfl

theorem joinLF_sp : ∀ s : List UInt8, joinLF ((sp s).1 :: (sp s).2) = s
  | [] => rfl
  | c :: r => by
    by_cases hc : c = 10
    · simp only [sp, hc, ↓reduceIte, joinLF_cons_cons, List.nil_append, joinLF_sp r]
    · simp only [sp, hc, ↓reduceIte, joinLF_head, joinLF_sp r]

theorem sp_noLF : ∀ s : List UInt8, 10 ∉ (sp s).1 ∧ ∀ l ∈ (sp s).2, 10 ∉ l
  | [] => by simp [sp]
  | c :: r => by
    obtain ⟨h1, h2⟩ := sp_noLF r
    by_cases hc : c = 10
    · simp only [sp, hc, ↓reduceIte, List.not_mem_nil, not_false_eq_true, List.mem_cons,
        forall_eq_or_imp, true_and]
      exact ⟨h1, h2⟩
    · simp only [sp, hc, ↓reduceIte, List.mem_cons, not_or]
      exact ⟨⟨Ne.symm hc, h1⟩, h2⟩

theorem sp_append (x : List UInt8) : ∀ l : List UInt8, 10 ∉ l →
    sp (l ++ x) = (l ++ (sp x).1, (sp x).2)
  | [], _ => by simp
  | c :: l, h => by
    simp only [List.mem_cons, not_or] at h
    simp [sp, Ne.symm h.1, sp_append x l h.2]

theorem sp_joinLF : ∀ (ls : List (List UInt8)) (l : List UInt8), (∀ m ∈ l :: ls, 10 ∉ m) →
    sp (joinLF (l :: ls)) = (l, ls)
  | [], l, h => by
    have := sp_append [] l (h l (by simp)); simp only [List.append_nil] at this
    rw [show joinLF [l] = l from rfl, this]; simp [sp]
  | m :: ls, l, h => by
    rw [joinLF_cons_cons, sp_append _ l (h l (by simp))]
    simp only [sp, ↓reduceIte, List.append_nil]
    rw [sp_joinLF ls m (fun k hk => h k (List.mem_cons_of_mem _ hk))]

/-- **Lines of a file**: `splitLF` cuts the file at every LF and nowhere else. -/
theorem splitLF_spec (s : List UInt8) :
    joinLF (splitLF s) = s ∧ (∀ l ∈ splitLF s, 10 ∉ l) ∧ splitLF s ≠ [] := by
  rw [splitLF_eq]
  refine ⟨joinLF_sp s, ?_, by simp⟩
  intro l hl
  obtain ⟨h1, h2⟩ := sp_noLF s
  simp only [List.mem_cons] at hl
  rcases hl with rfl | hl
  · exact h1
  · exact h2 l hl

theorem splitLF_joinLF (ls : List (List UInt8)) (hne : ls ≠ []) (h : ∀ l ∈ ls, 10 ∉ l) :
    splitLF (joinLF ls) = ls := by
  match ls, hne with
  | l :: ls, _ => rw [splitLF_eq, sp_joinLF ls l h]

/-- `stripCR` removes one final CR, if there is one. -/
theorem stripCR_spec (l : List UInt8) : l = stripCR l ∨ l = stripCR l ++ [13] := by
  unfold stripCR
  split
  · rename_i h
    right
    obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp h
    simp
  · left; rfl

/-- **PEM file**: `parse` accepts the bytes of a file exactly when its lines (cut at LF, one final
CR dropped from each) are explanatory text without `-----` and well-formed blocks, and returns
the blocks' labels and contents, in order. -/
theorem parse_iff (s : List UInt8) (bs : List (List UInt8 × List UInt8)) :
    parse s = some bs ↔
      ∃ segs : List Seg, (∀ x ∈ segs, x.WF) ∧ (splitLF s).map stripCR = segs.flatMap Seg.lines ∧
        bs = blocksOf segs :=
  parseLines_iff _ _

/-- The blocks with a given label, as byte arrays. -/
theorem blocksWith_iff (label pem : String) (ds : List ByteArray) :
    blocksWith label pem = some ds ↔
      ∃ bs, parse pem.toUTF8.toList = some bs ∧
        ds = (bs.filter (·.1 == label.toUTF8.toList)).map fun p => ⟨p.2.toArray⟩ := by
  unfold blocksWith
  cases parse pem.toUTF8.toList <;> simp [eq_comm]

end LeanTLS.Spec.Pem
