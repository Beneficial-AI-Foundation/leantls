import LeanTLS.Der.Props
/-!
# Universal types: each decoder is sound and complete for its X.690 content rule

* `asBool_iff`: only `01 01 FF` (TRUE) and `01 01 00` (FALSE) (§11.1).
* `asInt_iff`: `asInt v = some i ↔ v = intV i`; `intBytes` is the two's-complement value
  (`twos_intBytes`) in the fewest octets (`intMinimal_intBytes`), and it is the only such
  encoding (`intBytes_twos`).
* `asBits_iff`, `asOct_iff`, `asNull_iff`.
* `asOid_iff`: `asOid v = some arcs ↔ OidWF arcs ∧ v = oidV arcs`.
* `asTime_iff`: `asTime v = some t ↔ t.WF ∧ v = timeV t`.
-/
namespace LeanTLS.Der

/-! ## BOOLEAN, OCTET STRING, NULL -/

theorem asBool_iff (v : Value) (b : Bool) : asBool v = some b ↔ v = boolV b := by
  constructor
  · intro h
    unfold asBool at h
    split at h <;> simp_all [boolV]
  · rintro rfl; cases b <;> rfl

theorem asOct_iff (v : Value) (c : List Nat) : asOct v = some c ↔ v = octV c := by
  constructor
  · intro h; unfold asOct at h; split at h <;> simp_all [octV]
  · rintro rfl; rfl

theorem asNull_iff (v : Value) : asNull v = some () ↔ v = nullV := by
  constructor
  · intro h; unfold asNull at h; split at h <;> simp_all [nullV]
  · rintro rfl; rfl

/-! ## INTEGER -/

theorem natSigned_cases (m : Nat) :
    (m = 0 ∧ natSigned m = [0]) ∨
    (∃ d ds, digitsB 256 m = d :: ds ∧ 128 ≤ d ∧ natSigned m = 0 :: d :: ds) ∨
    (∃ d ds, digitsB 256 m = d :: ds ∧ d < 128 ∧ d ≠ 0 ∧ natSigned m = d :: ds) := by
  unfold natSigned
  have hB : (2 : Nat) ≤ 256 := by decide
  cases hd : digitsB 256 m with
  | nil => exact .inl ⟨(digitsB_eq_nil 256 m hB).mp hd, rfl⟩
  | cons d ds =>
    have h0 : d ≠ 0 := by have := digitsB_head 256 m hB; rw [hd] at this; simpa using this
    by_cases h : 128 ≤ d
    · exact .inr (.inl ⟨d, ds, rfl, h, by simp [h]⟩)
    · exact .inr (.inr ⟨d, ds, rfl, by omega, h0, by simp [h]⟩)

theorem natSigned_bytes (m : Nat) : ∀ b ∈ natSigned m, b < 256 := by
  have hl := digitsB_lt 256 m (by decide)
  rcases natSigned_cases m with ⟨_, h⟩ | ⟨d, ds, hd, _, h⟩ | ⟨d, ds, hd, _, _, h⟩ <;> rw [h]
  · simp
  · intro b hb; rw [hd] at hl; simp at hb; rcases hb with rfl | hb
    · omega
    · exact hl b (by simp [hb])
  · rw [← hd]; exact hl

theorem twos_nonneg_eq (b : Nat) (r : List Nat) (hb : b < 128) :
    twos (b :: r) = (valB 256 (b :: r) : Int) := by simp [twos, hb]

theorem twos_neg_eq (b : Nat) (r : List Nat) (hb : ¬ b < 128) :
    twos (b :: r) = (valB 256 (b :: r) : Int) - ((256 ^ (r.length + 1) : Nat) : Int) := by
  simp [twos, hb]

theorem twos_natSigned (m : Nat) : twos (natSigned m) = m := by
  have hB : (2 : Nat) ≤ 256 := by decide
  rcases natSigned_cases m with ⟨rfl, h⟩ | ⟨d, ds, hd, _, h⟩ | ⟨d, ds, hd, hlt, _, h⟩ <;> rw [h]
  · rfl
  · rw [twos_nonneg_eq _ _ (by decide), valB_cons, ← hd, valB_digitsB 256 m hB]; simp
  · rw [twos_nonneg_eq _ _ hlt, ← hd, valB_digitsB 256 m hB]

theorem intMinimal_natSigned (m : Nat) : intMinimal (natSigned m) = true := by
  rcases natSigned_cases m with ⟨_, h⟩ | ⟨d, ds, _, h1, h⟩ | ⟨d, ds, _, hlt, _, h⟩ <;> rw [h]
  · rfl
  · simp [intMinimal]; omega
  · cases ds with
    | nil => rfl
    | cons e es => simp [intMinimal]; omega

theorem natSigned_head (m : Nat) : ∃ b r, natSigned m = b :: r ∧ b < 128 := by
  rcases natSigned_cases m with ⟨_, h⟩ | ⟨d, ds, _, _, h⟩ | ⟨d, ds, _, hlt, _, h⟩
  · exact ⟨0, [], h, by decide⟩
  · exact ⟨0, d :: ds, h, by decide⟩
  · exact ⟨d, ds, h, hlt⟩

/-- Complement of octets. -/
def cpl (l : List Nat) : List Nat := l.map (255 - ·)

theorem valB_cpl : ∀ (l : List Nat), (∀ b ∈ l, b < 256) →
    valB 256 (cpl l) + valB 256 l + 1 = 256 ^ l.length
  | [], _ => by simp [cpl, valB]
  | d :: l, h => by
    have ih := valB_cpl l (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hd : d < 256 := h d List.mem_cons_self
    simp only [cpl, List.map_cons] at ih ⊢
    rw [valB_cons, valB_cons, List.length_map, List.length_cons, Nat.pow_succ]
    generalize 256 ^ l.length = P at ih ⊢
    have e : (255 - d) * P + d * P = 255 * P := by rw [← Nat.add_mul]; congr 1; omega
    rw [Nat.mul_comm P 256]
    omega

theorem cpl_cpl (l : List Nat) (h : ∀ b ∈ l, b < 256) : cpl (cpl l) = l := by
  unfold cpl
  rw [List.map_map]
  conv => rhs; rw [← List.map_id l]
  apply List.map_congr_left
  intro b hb; have := h b hb; simp; omega

theorem twos_cpl (b : Nat) (r : List Nat) (hb : b < 128) (hr : ∀ x ∈ b :: r, x < 256) :
    twos (cpl (b :: r)) = -(valB 256 (b :: r) : Int) - 1 := by
  have hv := valB_cpl (b :: r) hr
  simp only [cpl, List.map_cons] at hv ⊢
  rw [twos_neg_eq _ _ (by omega)]
  simp only [List.length_cons, List.length_map] at hv ⊢
  omega

theorem intBytes_nonneg (i : Int) (h : 0 ≤ i) : intBytes i = natSigned i.toNat := by
  simp [intBytes, h]

theorem intBytes_neg (i : Int) (h : i < 0) : intBytes i = cpl (natSigned (-i - 1).toNat) := by
  simp [intBytes, cpl, show ¬ 0 ≤ i by omega]

/-- `intBytes` has the right value (X.690 §8.3.3). -/
theorem twos_intBytes (i : Int) : twos (intBytes i) = i := by
  by_cases h : 0 ≤ i
  · rw [intBytes_nonneg i h, twos_natSigned]; omega
  · rw [intBytes_neg i (by omega)]
    obtain ⟨b, r, hbr, hb⟩ := natSigned_head (-i - 1).toNat
    have hbytes := natSigned_bytes (-i - 1).toNat
    rw [hbr] at hbytes ⊢
    rw [twos_cpl b r hb hbytes]
    have := twos_natSigned (-i - 1).toNat
    rw [hbr, twos_nonneg_eq _ _ hb] at this
    omega

theorem intMinimal_cpl (l : List Nat) (hl : ∀ b ∈ l, b < 256) (hm : intMinimal l = true) :
    intMinimal (cpl l) = true := by
  match l, hm with
  | [_], _ => rfl
  | b0 :: b1 :: r, hm =>
    have h0 := hl b0 (by simp); have h1 := hl b1 (by simp)
    simp [intMinimal, cpl] at hm ⊢; omega

/-- `intBytes` uses the fewest octets (X.690 §8.3.2). -/
theorem intMinimal_intBytes (i : Int) : intMinimal (intBytes i) = true := by
  by_cases h : 0 ≤ i
  · rw [intBytes_nonneg i h]; exact intMinimal_natSigned _
  · rw [intBytes_neg i (by omega)]
    exact intMinimal_cpl _ (natSigned_bytes _) (intMinimal_natSigned _)

theorem intBytes_bytes (i : Int) : ∀ b ∈ intBytes i, b < 256 := by
  by_cases h : 0 ≤ i
  · rw [intBytes_nonneg i h]; exact natSigned_bytes _
  · rw [intBytes_neg i (by omega)]; intro b hb; simp [cpl] at hb; obtain ⟨a, _, rfl⟩ := hb; omega

/-- A minimal encoding with a clear top bit is `natSigned` of its value. -/
theorem natSigned_valB (b : Nat) (r : List Nat) (hb : b < 128) (hr : ∀ x ∈ b :: r, x < 256)
    (hm : intMinimal (b :: r) = true) : natSigned (valB 256 (b :: r)) = b :: r := by
  have hB : (2 : Nat) ≤ 256 := by decide
  by_cases h0 : b = 0
  · subst h0
    cases r with
    | nil =>
      rw [show valB 256 [0] = 0 from rfl]; unfold natSigned; rw [digitsB_zero]
    | cons b1 r' =>
      have hb1 : 128 ≤ b1 := by simp [intMinimal] at hm; omega
      have hv : valB 256 (0 :: b1 :: r') = valB 256 (b1 :: r') := by rw [valB_cons]; simp
      have hd : digitsB 256 (valB 256 (b1 :: r')) = b1 :: r' :=
        digitsB_valB 256 hB _ (fun x hx => hr x (List.mem_cons_of_mem _ hx)) (by simp; omega)
      rw [hv]; unfold natSigned; rw [hd]; simp [hb1]
  · have hd : digitsB 256 (valB 256 (b :: r)) = b :: r :=
      digitsB_valB 256 hB _ hr (by simpa using h0)
    unfold natSigned; rw [hd]; simp; omega

/-- **INTEGER encodings are unique**: a minimal two's-complement octet string is `intBytes` of
    its value. -/
theorem intBytes_twos (c : List Nat) (hm : intMinimal c = true) (hc : ∀ b ∈ c, b < 256) :
    intBytes (twos c) = c := by
  match c, hm with
  | b :: r, hm =>
    by_cases hb : b < 128
    · rw [twos_nonneg_eq _ _ hb, intBytes_nonneg _ (by omega)]
      simp only [Int.toNat_natCast]
      exact natSigned_valB b r hb hc hm
    · have hv := valB_lt 256 (b :: r) hc
      have ht := twos_neg_eq b r hb
      simp only [List.length_cons] at hv
      rw [ht, intBytes_neg _ (by omega)]
      -- the complement starts below 128 and is minimal
      have hcb : ∀ x ∈ cpl (b :: r), x < 256 := by
        intro x hx; simp [cpl] at hx; omega
      have hcm : intMinimal (cpl (b :: r)) = true := intMinimal_cpl _ hc hm
      have hcv := valB_cpl (b :: r) hc
      simp only [List.length_cons] at hcv
      have he : (-((valB 256 (b :: r) : Int) - ((256 ^ (r.length + 1) : Nat) : Int)) - 1).toNat =
          valB 256 (cpl (b :: r)) := by omega
      rw [he]
      have hhead : 255 - b < 128 := by omega
      have := natSigned_valB (255 - b) (cpl r) hhead (by simpa [cpl] using hcb)
        (by simpa [cpl] using hcm)
      simp only [cpl, List.map_cons] at this ⊢
      rw [this]
      have := cpl_cpl (b :: r) hc
      simpa [cpl] using this

theorem intOf_iff (c : List Nat) (i : Int) : intOf c = some i ↔ c = intBytes i := by
  constructor
  · intro h
    unfold intOf at h
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hc
      cases h
      exact (intBytes_twos c hc.1 hc.2).symm
    · cases h
  · rintro rfl
    have h1 := intMinimal_intBytes i
    have h2 := intBytes_bytes i
    simp [intOf, h1, twos_intBytes, List.all_eq_true.mpr (fun b hb => decide_eq_true (h2 b hb))]

/-- **INTEGER**: `asInt` accepts exactly the DER encodings `intV i`. -/
theorem asInt_iff (v : Value) (i : Int) : asInt v = some i ↔ v = intV i := by
  constructor
  · intro h; unfold asInt at h; split at h
    · rw [intOf_iff] at h; subst h; rfl
    · cases h
  · rintro rfl; exact (intOf_iff _ _).mpr rfl

theorem asNat_iff (v : Value) (n : Nat) : asNat v = some n ↔ v = intV n := by
  constructor
  · intro h; unfold asNat at h
    split at h
    · rename_i i hi
      split at h
      · cases h; rw [asInt_iff] at hi; rw [hi]; congr 1; omega
      · cases h
    · cases h
  · rintro rfl
    simp [asNat, (asInt_iff (intV n) n).mpr rfl]

/-! ## BIT STRING -/

theorem bitsOk_iff (u : Nat) (bs : List Nat) : bitsOk u bs = true ↔ BitStr.WF ⟨u, bs⟩ := by
  simp only [bitsOk, BitStr.WF, Bool.and_eq_true, decide_eq_true_eq]
  cases bs <;> simp

theorem asBits_iff (v : Value) (b : BitStr) : asBits v = some b ↔ b.WF ∧ v = bitsV b := by
  constructor
  · intro h; unfold asBits at h
    split at h
    · rename_i u bs
      split at h
      · rename_i hok; cases h; exact ⟨(bitsOk_iff _ _).mp hok, rfl⟩
      · cases h
    · cases h
  · rintro ⟨hw, rfl⟩
    have := (bitsOk_iff b.unused b.bytes).mpr hw
    simp [asBits, bitsV, this]

/-! ## OBJECT IDENTIFIER -/

theorem subids_cont : ∀ (ds : List Nat) (l : List Nat) (acc : Nat) (st : Bool),
    (∀ x ∈ ds, x < 128) → (st = true → ds.head? ≠ some 0) →
    subids (ds.map (· + 128) ++ l) acc st =
      subids l (ds.foldl (fun a x => a * 128 + x) acc) (st && ds.isEmpty)
  | [], l, acc, st, _, _ => by simp
  | x :: xs, l, acc, st, hx, hst => by
    have h1 : x < 128 := hx x List.mem_cons_self
    have hnz : ¬ (st = true ∧ x + 128 = 128) := by
      intro ⟨hs, he⟩; have := hst hs; simp at this; omega
    simp only [List.map_cons, List.cons_append, subids]
    have hc1 : ¬(256 ≤ x + 128 ∨ (st = true ∧ x + 128 = 128)) := by
      intro h; rcases h with h | h
      · omega
      · exact hnz h
    rw [if_neg hc1, if_neg (show ¬ x + 128 < 128 by omega)]
    rw [subids_cont xs l _ false (fun y hy => hx y (List.mem_cons_of_mem _ hy)) (by simp)]
    simp [show x + 128 - 128 = x by omega]

theorem subids_b128 (n : Nat) (rest : List Nat) :
    subids (b128 n ++ rest) 0 true = (subids rest 0 true).map (n :: ·) := by
  have hB : (2 : Nat) ≤ 128 := by decide
  unfold b128
  rw [List.append_assoc, subids_cont _ _ 0 true (digitsB_lt 128 _ hB) (fun _ => digitsB_head 128 _ hB)]
  have hm : n % 128 < 128 := Nat.mod_lt _ (by decide)
  simp only [List.singleton_append, subids]
  rw [if_neg (by omega), if_pos hm]
  have : (digitsB 128 (n / 128)).foldl (fun a x => a * 128 + x) 0 = n / 128 := by
    have := valB_digitsB 128 (n / 128) hB; unfold valB at this; exact this
  rw [this, Nat.div_add_mod' n 128]

theorem subids_flatMap (ns : List Nat) : subids (ns.flatMap b128) 0 true = some ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih => rw [List.flatMap_cons, subids_b128, ih]; rfl

/-- What `subids` reads: one subidentifier, then the rest. -/
theorem subids_sound : ∀ (c : List Nat) (acc : Nat) (st : Bool) (ns : List Nat),
    subids c acc st = some ns →
      (ns = [] → c = [] ∧ st = true) ∧
      (∀ n ns', ns = n :: ns' → ∃ (ds : List Nat) (d : Nat) (rest : List Nat), c = ds.map (· + 128) ++ d :: rest ∧
        (∀ x ∈ ds, x < 128) ∧ d < 128 ∧ (st = true → ds.head? ≠ some 0) ∧
        n = ds.foldl (fun a x => a * 128 + x) acc * 128 + d ∧ subids rest 0 true = some ns')
  | [], acc, st, ns, h => by
    simp only [subids] at h
    split at h
    · cases h; exact ⟨fun _ => ⟨rfl, by assumption⟩, fun n ns' e => by cases e⟩
    · cases h
  | b :: r, acc, st, ns, h => by
    simp only [subids] at h
    split at h
    · cases h
    · rename_i hbad
      split at h
      · rename_i hb
        cases hr : subids r 0 true with
        | none => rw [hr] at h; cases h
        | some ns'' =>
          rw [hr] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          refine ⟨fun e => (by cases e), fun n ns' e => ?_⟩
          simp only [List.cons.injEq] at e; obtain ⟨rfl, rfl⟩ := e
          exact ⟨[], b, r, rfl, by simp, hb, by simp, by simp, hr⟩
      · rename_i hb
        obtain ⟨h1, h2⟩ := subids_sound r _ false ns h
        refine ⟨fun e => (by have := (h1 e).2; cases this), fun n ns' e => ?_⟩
        obtain ⟨ds, d, rest, hc, hds, hd, _, hn, hrest⟩ := h2 n ns' e
        refine ⟨(b - 128) :: ds, d, rest, ?_, ?_, hd, ?_, ?_, hrest⟩
        · rw [hc]; simp; omega
        · intro x hx; simp only [List.mem_cons] at hx; rcases hx with hx | hx
          · omega
          · exact hds x hx
        · intro hs; simp only [List.head?_cons, ne_eq, Option.some.injEq]
          intro h0; apply hbad; right; exact ⟨hs, by omega⟩
        · rw [hn]; simp

theorem subids_eq_flatMap : ∀ (ns c : List Nat), subids c 0 true = some ns → c = ns.flatMap b128
  | [], c, h => by have := (subids_sound c 0 true [] h).1 rfl; simp [this.1]
  | n :: ns, c, h => by
    have hB : (2 : Nat) ≤ 128 := by decide
    obtain ⟨ds, d, rest, hc, hds, hd, hh, hn, hrest⟩ := (subids_sound c 0 true _ h).2 n ns rfl
    have ih := subids_eq_flatMap ns rest hrest
    rw [hc, ih, List.flatMap_cons]
    have hv : ds.foldl (fun a x => a * 128 + x) 0 = valB 128 ds := rfl
    rw [hv] at hn
    have hq : n / 128 = valB 128 ds := by
      rw [hn, Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hd]; simp
    have hr : n % 128 = d := by rw [hn, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd]
    simp only [b128, hq, hr, digitsB_valB 128 hB ds hds (hh rfl), List.append_assoc,
      List.singleton_append]

theorem firstArcs_spec (s : Nat) : ∃ x y, firstArcs s = [x, y] ∧ 40 * x + y = s ∧ x ≤ 2 ∧
    (x < 2 → y < 40) := by
  unfold firstArcs
  split
  · refine ⟨0, s, rfl, ?_, ?_, ?_⟩ <;> omega
  · split
    · refine ⟨1, s - 40, rfl, ?_, ?_, ?_⟩ <;> omega
    · refine ⟨2, s - 80, rfl, ?_, ?_, ?_⟩ <;> omega

theorem firstArcs_eq (x y : Nat) (hx : x ≤ 2) (hy : x < 2 → y < 40) :
    firstArcs (40 * x + y) = [x, y] := by
  unfold firstArcs
  split
  · have : x = 0 := by omega
    subst this; simp
  · split
    · have : x = 1 := by omega
      subst this; simp <;> omega
    · have : x = 2 := by
        rcases Nat.lt_or_ge x 2 with h | h
        · have := hy h; omega
        · omega
      subst this; simp <;> omega

theorem oidOf_iff (c arcs : List Nat) : oidOf c = some arcs ↔ OidWF arcs ∧ c = oidBytes arcs := by
  constructor
  · intro h
    unfold oidOf at h
    split at h
    · rename_i s rest hs
      cases h
      obtain ⟨x, y, hf, hxy, hx, hy⟩ := firstArcs_spec s
      rw [hf]
      refine ⟨⟨x, y, rest, rfl, hx, hy⟩, ?_⟩
      rw [subids_eq_flatMap _ c hs, List.flatMap_cons, ← hxy]
      rfl
    · cases h
  · rintro ⟨⟨x, y, rest, rfl, hx, hy⟩, rfl⟩
    have : oidBytes (x :: y :: rest) = ((40 * x + y) :: rest).flatMap b128 := by
      simp [oidBytes, List.flatMap_cons]
    simp only [oidOf, this, subids_flatMap, firstArcs_eq x y hx hy]
    rfl

/-- **OBJECT IDENTIFIER**: `asOid` accepts exactly the DER encodings of valid OIDs. -/
theorem asOid_iff (v : Value) (arcs : List Nat) : asOid v = some arcs ↔ OidWF arcs ∧ v = oidV arcs := by
  constructor
  · intro h; unfold asOid at h
    split at h
    · rw [oidOf_iff] at h; exact ⟨h.1, by rw [h.2]; rfl⟩
    · cases h
  · rintro ⟨hw, rfl⟩; exact (oidOf_iff _ _).mpr ⟨hw, rfl⟩

/-! ## Time -/

theorem num2_iff (a b n : Nat) :
    num2 a b = some n ↔ 48 ≤ a ∧ a ≤ 57 ∧ 48 ≤ b ∧ b ≤ 57 ∧ n = 10 * (a - 48) + (b - 48) := by
  unfold num2 digit?
  by_cases ha : 48 ≤ a ∧ a ≤ 57 <;> by_cases hb : 48 ≤ b ∧ b ≤ 57 <;> simp [ha, hb] <;> omega

theorem num2_dig (n : Nat) : num2 (48 + n / 10 % 10) (48 + n % 10) = some (n % 100) :=
  (num2_iff _ _ _).mpr ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem mkTime_iff (g : Bool) (y mo d h mi s : Nat) (t : Time) :
    mkTime g y mo d h mi s = some t ↔ t = ⟨g, y, mo, d, h, mi, s⟩ ∧
      1 ≤ mo ∧ mo ≤ 12 ∧ 1 ≤ d ∧ d ≤ daysIn y mo ∧ h < 24 ∧ mi < 60 ∧ s < 60 := by
  unfold mkTime
  split
  · rename_i hc; simp only [Option.some.injEq]; constructor
    · intro e; exact ⟨e.symm, hc⟩
    · intro ⟨e, _⟩; exact e.symm
  · rename_i hc; simp only [reduceCtorEq, false_iff]; intro ⟨_, h⟩; exact hc h

theorem daysIn_le (y m : Nat) : daysIn y m ≤ 31 := by
  unfold daysIn; split
  · split <;> omega
  · split <;> omega

/-- **Time**: `asTime` accepts exactly the DER UTCTime / GeneralizedTime encodings of real
    dates (RFC 5280 §4.1.2.5). -/
theorem asTime_iff (v : Value) (t : Time) : asTime v = some t ↔ t.WF ∧ v = timeV t := by
  constructor
  · intro h
    unfold asTime at h
    split at h
    · split at h
      · rename_i y1 y2 m1 m2 d1 d2 h1 h2 i1 i2 s1 s2 yy mo dd hh mi ss hy hmo hdd hhh hmi hss
        rw [num2_iff] at hy hmo hdd hhh hmi hss
        obtain ⟨rfl, hmo1, hmo2, hd1, hd2, hh24, hmi60, hs60⟩ := (mkTime_iff _ _ _ _ _ _ _ _).mp h
        refine ⟨?_, ?_⟩
        · simp only [Time.WF]; refine ⟨hmo1, hmo2, hd1, hd2, hh24, hmi60, hs60, ?_⟩
          simp only [Bool.false_eq_true, ↓reduceIte]; split <;> omega
        · simp only [timeV, Bool.false_eq_true, ↓reduceIte, dig2, List.cons_append,
            List.nil_append, Value.prim.injEq, true_and, List.cons.injEq, and_true]
          split <;> omega
      · cases h
    · split at h
      · rename_i y1 y2 y3 y4 m1 m2 d1 d2 h1 h2 i1 i2 s1 s2 yh yl mo dd hh mi ss hyh hyl hmo hdd hhh hmi hss
        rw [num2_iff] at hyh hyl hmo hdd hhh hmi hss
        obtain ⟨rfl, hmo1, hmo2, hd1, hd2, hh24, hmi60, hs60⟩ := (mkTime_iff _ _ _ _ _ _ _ _).mp h
        refine ⟨?_, ?_⟩
        · simp only [Time.WF]; refine ⟨hmo1, hmo2, hd1, hd2, hh24, hmi60, hs60, ?_⟩
          simp only [↓reduceIte]; omega
        · simp only [timeV, ↓reduceIte, dig2, dig4, List.cons_append, List.nil_append,
            Value.prim.injEq, true_and, List.cons.injEq, and_true]
          omega
      · cases h
    · cases h
  · rintro ⟨hw, rfl⟩
    obtain ⟨hmo1, hmo2, hd1, hd2, hh, hmi, hs, hy⟩ := hw
    have hdl := daysIn_le t.year t.month
    cases hg : t.generalized
    · simp only [hg, Bool.false_eq_true, ↓reduceIte] at hy
      simp only [timeV, hg, Bool.false_eq_true, ↓reduceIte, dig2, List.cons_append, List.nil_append,
        asTime]
      rw [num2_dig (t.year % 100), num2_dig t.month, num2_dig t.day, num2_dig t.hour,
        num2_dig t.minute, num2_dig t.second]
      simp only [Nat.mod_eq_of_lt (show t.month < 100 by omega),
        Nat.mod_eq_of_lt (show t.day < 100 by omega), Nat.mod_eq_of_lt (show t.hour < 100 by omega),
        Nat.mod_eq_of_lt (show t.minute < 100 by omega), Nat.mod_eq_of_lt (show t.second < 100 by omega),
        Nat.mod_mod]
      have hyear : (if 50 ≤ t.year % 100 then 1900 + t.year % 100 else 2000 + t.year % 100) = t.year := by
        split <;> omega
      rw [hyear, (mkTime_iff _ _ _ _ _ _ _ t).mpr ⟨by cases t; simp_all, hmo1, hmo2, hd1, hd2, hh, hmi, hs⟩]
    · simp only [hg, ↓reduceIte] at hy
      simp only [timeV, hg, ↓reduceIte, dig2, dig4, List.cons_append, List.nil_append, asTime]
      have e1 : t.year / 1000 % 10 = t.year / 100 / 10 % 10 := by omega
      rw [e1, num2_dig (t.year / 100), num2_dig t.year, num2_dig t.month, num2_dig t.day,
        num2_dig t.hour, num2_dig t.minute, num2_dig t.second]
      simp only [Nat.mod_eq_of_lt (show t.month < 100 by omega),
        Nat.mod_eq_of_lt (show t.day < 100 by omega), Nat.mod_eq_of_lt (show t.hour < 100 by omega),
        Nat.mod_eq_of_lt (show t.minute < 100 by omega), Nat.mod_eq_of_lt (show t.second < 100 by omega)]
      have hyear : 100 * (t.year / 100 % 100) + t.year % 100 = t.year := by omega
      rw [hyear, (mkTime_iff _ _ _ _ _ _ _ t).mpr ⟨by cases t; simp_all, hmo1, hmo2, hd1, hd2, hh, hmi, hs⟩]

end LeanTLS.Der
