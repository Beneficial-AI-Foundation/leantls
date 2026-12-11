import LeanTLS.Der.X509Decode
import LeanTLS.Der.Types
/-!
# RFC 5280 decoders: sound and complete

For each structure `X` of `LeanTLS.Der.X509Spec`, `decX v = some x ↔ XWF x ∧ v = xV x`.
Together with `decode_iff` this gives `parseCertificate_iff`: the certificate parser returns
`c` exactly when the input octets are the DER encoding of `c`, `c` satisfies RFC 5280's
structural rules (`Certificate.WF`) and the whole value is well-formed DER.
-/
namespace LeanTLS.Der

theorem mapO_iff {α β : Type} (f : α → Option β) (g : β → α) (P : β → Prop)
    (h : ∀ x b, f x = some b ↔ P b ∧ x = g b) :
    ∀ (xs : List α) (bs : List β), mapO f xs = some bs ↔ (∀ b ∈ bs, P b) ∧ xs = bs.map g
  | [], bs => by cases bs <;> simp [mapO]
  | x :: xs, bs => by
    simp only [mapO]
    constructor
    · intro hm
      split at hm
      · cases hm
      · rename_i b hb
        cases hr : mapO f xs with
        | none => rw [hr] at hm; cases hm
        | some bs' =>
          rw [hr] at hm; simp only [Option.map_some, Option.some.injEq] at hm; subst hm
          obtain ⟨h1, h2⟩ := (mapO_iff f g P h xs bs').mp hr
          obtain ⟨hp, hx⟩ := (h x b).mp hb
          refine ⟨?_, by rw [hx, h2]; rfl⟩
          intro c hc; simp only [List.mem_cons] at hc
          rcases hc with hc | hc
          · rw [hc]; exact hp
          · exact h1 c hc
    · rintro ⟨hp, he⟩
      cases bs with
      | nil => cases he
      | cons b bs' =>
        simp only [List.map_cons, List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        rw [(h _ b).mpr ⟨hp b (by simp), rfl⟩]
        simp only
        rw [(mapO_iff f g P h _ bs').mpr ⟨fun c hc => hp c (by simp [hc]), rfl⟩]
        rfl

theorem noDup_iff : ∀ (l : List (List Nat)), noDup l = true ↔ l.Nodup
  | [] => by simp [noDup]
  | x :: xs => by simp [noDup, noDup_iff xs, List.nodup_cons]

/-! ## Forward facts about the universal decoders -/

theorem asOid_oidV (a : List Nat) (h : OidWF a) : asOid (oidV a) = some a := (asOid_iff _ _).mpr ⟨h, rfl⟩
theorem asInt_intV (i : Int) : asInt (intV i) = some i := (asInt_iff _ _).mpr rfl
theorem asNat_intV (n : Nat) : asNat (intV n) = some n := (asNat_iff _ _).mpr rfl
theorem asBool_boolV (b : Bool) : asBool (boolV b) = some b := (asBool_iff _ _).mpr rfl
theorem asOct_octV (c : List Nat) : asOct (octV c) = some c := (asOct_iff _ _).mpr rfl
theorem asBits_bitsV (b : BitStr) (h : b.WF) : asBits (bitsV b) = some b := (asBits_iff _ _).mpr ⟨h, rfl⟩
theorem asTime_timeV (t : Time) (h : t.WF) : asTime (timeV t) = some t := (asTime_iff _ _).mpr ⟨h, rfl⟩

theorem intV_tag (i : Int) : (intV i).tag = 2 := rfl
theorem timeV_tag (t : Time) : (timeV t).tag = 0x17 ∨ (timeV t).tag = 0x18 := by
  unfold timeV; split <;> simp [Value.tag]

/-- `asNat` on a value of another tag fails, and an `INTEGER` is never a `BOOLEAN`. -/
theorem asBool_intV (i : Int) : asBool (intV i) = none := by
  cases h : asBool (intV i) with
  | none => rfl
  | some b => have := (asBool_iff _ _).mp h; cases b <;> simp [intV, boolV] at this

/-! ## AlgorithmIdentifier, Name, Validity, SPKI, Extension -/

theorem decAlg_iff (v : Value) (a : AlgId) : decAlg v = some a ↔ a.WF ∧ v = algV a := by
  constructor
  · intro h
    unfold decAlg at h
    split at h
    · rename_i o
      cases ho : asOid o with
      | none => rw [ho] at h; cases h
      | some oid =>
        rw [ho] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨hw, rfl⟩ := (asOid_iff _ _).mp ho
        exact ⟨hw, rfl⟩
    · rename_i o p
      cases ho : asOid o with
      | none => rw [ho] at h; cases h
      | some oid =>
        rw [ho] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨hw, rfl⟩ := (asOid_iff _ _).mp ho
        exact ⟨hw, rfl⟩
    · cases h
  · rintro ⟨hw, rfl⟩
    obtain ⟨oid, params⟩ := a
    cases params <;> simp [algV, seqV, decAlg, asOid_oidV _ hw]

theorem decAtv_iff (v : Value) (a : Atv) : decAtv v = some a ↔ OidWF a.1 ∧ v = atvV a := by
  constructor
  · intro h
    unfold decAtv at h
    split at h
    · rename_i o x
      cases ho : asOid o with
      | none => rw [ho] at h; cases h
      | some oid =>
        rw [ho] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
        obtain ⟨hw, rfl⟩ := (asOid_iff _ _).mp ho
        exact ⟨hw, rfl⟩
    · cases h
  · rintro ⟨hw, rfl⟩
    simp [atvV, seqV, decAtv, asOid_oidV _ hw]

theorem decRdn_iff (v : Value) (r : Rdn) : decRdn v = some r ↔ RdnWF r ∧ v = rdnV r := by
  constructor
  · intro h
    unfold decRdn at h
    split at h
    · rename_i a as
      obtain ⟨h1, h2⟩ := (mapO_iff decAtv atvV (fun a => OidWF a.1) decAtv_iff _ _).mp h
      refine ⟨⟨?_, h1⟩, by rw [rdnV, setV, ← h2]⟩
      intro e; subst e; cases h2
    · cases h
  · rintro ⟨⟨hne, hw⟩, rfl⟩
    cases r with
    | nil => exact absurd rfl hne
    | cons a as =>
      simp only [rdnV, setV, List.map_cons, decRdn]
      rw [← List.map_cons, (mapO_iff decAtv atvV (fun a => OidWF a.1) decAtv_iff _ _).mpr ⟨hw, rfl⟩]

theorem decName_iff (v : Value) (n : Name) : decName v = some n ↔ NameWF n ∧ v = nameV n := by
  constructor
  · intro h
    unfold decName at h
    split at h
    · obtain ⟨h1, h2⟩ := (mapO_iff decRdn rdnV RdnWF decRdn_iff _ _).mp h
      exact ⟨h1, by rw [nameV, seqV, ← h2]⟩
    · cases h
  · rintro ⟨hw, rfl⟩
    simp only [nameV, seqV, decName]
    exact (mapO_iff decRdn rdnV RdnWF decRdn_iff _ _).mpr ⟨hw, rfl⟩

theorem decValidity_iff (v : Value) (x : Validity) :
    decValidity v = some x ↔ (x.notBefore.WF ∧ x.notAfter.WF) ∧ v = validityV x := by
  constructor
  · intro h
    unfold decValidity at h
    split at h
    · split at h
      · rename_i a b t1 t2 h1 h2
        cases h
        obtain ⟨w1, rfl⟩ := (asTime_iff _ _).mp h1
        obtain ⟨w2, rfl⟩ := (asTime_iff _ _).mp h2
        exact ⟨⟨w1, w2⟩, rfl⟩
      · cases h
    · cases h
  · rintro ⟨⟨w1, w2⟩, rfl⟩
    simp [validityV, seqV, decValidity, asTime_timeV _ w1, asTime_timeV _ w2]

theorem decSpki_iff (v : Value) (x : Spki) :
    decSpki v = some x ↔ (x.alg.WF ∧ x.key.WF) ∧ v = spkiV x := by
  constructor
  · intro h
    unfold decSpki at h
    split at h
    · split at h
      · rename_i a k t1 t2 h1 h2
        cases h
        obtain ⟨w1, rfl⟩ := (decAlg_iff _ _).mp h1
        obtain ⟨w2, rfl⟩ := (asBits_iff _ _).mp h2
        exact ⟨⟨w1, w2⟩, rfl⟩
      · cases h
    · cases h
  · rintro ⟨⟨w1, w2⟩, rfl⟩
    simp [spkiV, seqV, decSpki, (decAlg_iff _ _).mpr ⟨w1, rfl⟩, asBits_bitsV _ w2]

theorem decExt_iff (v : Value) (e : Ext) : decExt v = some e ↔ OidWF e.oid ∧ v = extV e := by
  constructor
  · intro h
    unfold decExt at h
    split at h
    · split at h
      · rename_i o x oid val h1 h2
        cases h
        obtain ⟨w1, rfl⟩ := (asOid_iff _ _).mp h1
        rw [asOct_iff] at h2; subst h2
        exact ⟨w1, by simp [extV, seqV]⟩
      · cases h
    · split at h
      · rename_i o c x oid val h1 h2 h3
        cases h
        obtain ⟨w1, rfl⟩ := (asOid_iff _ _).mp h1
        rw [asBool_iff] at h2; subst h2
        rw [asOct_iff] at h3; subst h3
        exact ⟨w1, by simp [extV, seqV]⟩
      · cases h
    · cases h
  · rintro ⟨hw, rfl⟩
    obtain ⟨oid, crit, val⟩ := e
    cases crit <;> simp [extV, seqV, decExt, asOid_oidV _ hw, asOct_octV, asBool_boolV]

/-! ## TBSCertificate -/

theorem decVersion_iff (l : List Value) (n : Nat) (r : List Value) :
    decVersion l = some (n, r) ↔
      (n = 0 ∧ r = l ∧ ∀ v r', l = v :: r' → v.tag ≠ 0xa0) ∨
      ((n = 1 ∨ n = 2) ∧ l = .cons 0xa0 [intV n] :: r) := by
  constructor
  · intro h
    cases l with
    | nil => simp [decVersion] at h; obtain ⟨rfl, rfl⟩ := h; left; simp
    | cons v rest =>
      simp only [decVersion] at h
      split at h
      · rename_i ht
        split at h
        · rename_i t x
          split at h
          · rename_i m hm
            split at h
            · rename_i hn
              simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
              rw [asNat_iff] at hm; subst hm
              simp [Value.tag] at ht; subst ht
              exact .inr ⟨hn, rfl⟩
            · cases h
          · cases h
        · cases h
      · rename_i ht
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        left; refine ⟨rfl, rfl, ?_⟩
        intro w r' e; simp only [List.cons.injEq] at e; rw [← e.1]; exact ht
  · rintro (⟨rfl, rfl, ht⟩ | ⟨hn, rfl⟩)
    · cases r with
      | nil => rfl
      | cons v rest =>
        simp [decVersion, ht v rest rfl]
    · simp [decVersion, Value.tag, asNat_intV, hn]

theorem optF_iff {α : Type} (tag : Nat) (dec : Value → Option α) (l : List Value) (o : Option α)
    (r : List Value) :
    optF tag dec l = some (o, r) ↔
      (o = none ∧ r = l ∧ ∀ v r', l = v :: r' → v.tag ≠ tag) ∨
      (∃ a v, o = some a ∧ l = v :: r ∧ v.tag = tag ∧ dec v = some a) := by
  constructor
  · intro h
    cases l with
    | nil => simp [optF] at h; obtain ⟨rfl, rfl⟩ := h; left; simp
    | cons v rest =>
      simp only [optF] at h
      split at h
      · rename_i ht
        cases hd : dec v with
        | none => rw [hd] at h; cases h
        | some a =>
          rw [hd] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .inr ⟨a, v, rfl, rfl, ht, hd⟩
      · rename_i ht
        simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        left; refine ⟨rfl, rfl, ?_⟩
        intro w r' e; simp only [List.cons.injEq] at e; rw [← e.1]; exact ht
  · rintro (⟨rfl, rfl, ht⟩ | ⟨a, v, rfl, rfl, ht, hd⟩)
    · cases r with
      | nil => rfl
      | cons v rest => simp [optF, ht v rest rfl]
    · simp [optF, ht, hd]

theorem decUid_iff (tag : Nat) (v : Value) (b : BitStr) :
    decUid tag v = some b ↔ b.WF ∧ v = uidV tag b := by
  constructor
  · intro h
    unfold decUid at h
    split at h
    · rename_i t u bs
      split at h
      · rename_i hc
        cases h
        exact ⟨(bitsOk_iff _ _).mp hc.2, by rw [hc.1]; rfl⟩
      · cases h
    · cases h
  · rintro ⟨hw, rfl⟩
    simp [decUid, uidV, (bitsOk_iff _ _).mpr hw]

theorem decExts_iff (v : Value) (es : List Ext) :
    decExts v = some es ↔ (es ≠ [] ∧ (∀ e ∈ es, OidWF e.oid) ∧ (es.map (·.oid)).Nodup) ∧
      v = .cons 0xa3 [seqV (es.map extV)] := by
  constructor
  · intro h
    unfold decExts at h
    split at h
    · rename_i e es0
      split at h
      · rename_i l hl
        split at h
        · rename_i hn
          cases h
          obtain ⟨h1, h2⟩ := (mapO_iff decExt extV (fun e => OidWF e.oid) decExt_iff _ _).mp hl
          refine ⟨⟨?_, h1, (noDup_iff _).mp hn⟩, by rw [seqV, ← h2]⟩
          intro e; subst e; cases h2
        · cases h
      · cases h
    · cases h
  · rintro ⟨⟨hne, hw, hn⟩, rfl⟩
    cases es with
    | nil => exact absurd rfl hne
    | cons e es =>
      simp only [seqV, List.map_cons, decExts]
      rw [← List.map_cons, (mapO_iff decExt extV (fun e => OidWF e.oid) decExt_iff _ _).mpr ⟨hw, rfl⟩]
      simp only
      rw [if_pos ((noDup_iff _).mpr hn)]

theorem uidV_tag (tag : Nat) (b : BitStr) : (uidV tag b).tag = tag := rfl

/-- The tag of the first optional TBS field present, if any. -/
theorem tail_tags (iu su : Option BitStr) (ex : Option (List Ext)) :
    ∀ v r', (iu.map (uidV 0x81)).toList ++ (su.map (uidV 0x82)).toList ++
      (ex.map fun es => Value.cons 0xa3 [seqV (es.map extV)]).toList = v :: r' →
      v.tag = 0x81 ∨ v.tag = 0x82 ∨ v.tag = 0xa3 := by
  intro v r' h
  cases iu <;> cases su <;> cases ex <;> simp at h <;>
    (try obtain ⟨rfl, -⟩ := h) <;> simp [uidV, Value.tag]

theorem tail_tags2 (su : Option BitStr) (ex : Option (List Ext)) :
    ∀ v r', (su.map (uidV 0x82)).toList ++
      (ex.map fun es => Value.cons 0xa3 [seqV (es.map extV)]).toList = v :: r' →
      v.tag = 0x82 ∨ v.tag = 0xa3 := by
  intro v r' h
  cases su <;> cases ex <;> simp at h <;> (try obtain ⟨rfl, -⟩ := h) <;> simp [uidV, Value.tag]

theorem tail_tags3 (ex : Option (List Ext)) :
    ∀ v r', (ex.map fun es => Value.cons 0xa3 [seqV (es.map extV)]).toList = v :: r' →
      v.tag = 0xa3 := by
  intro v r' h
  cases ex <;> simp at h; obtain ⟨rfl, -⟩ := h; simp [Value.tag]

theorem tbs_items (t : Tbs) : tbsV t = Value.cons 0x30 (
    (if t.version = 0 then [] else [.cons 0xa0 [intV t.version]]) ++
    (intV t.serial :: algV t.sigAlg :: nameV t.issuer :: validityV t.validity :: nameV t.subject ::
      spkiV t.spki :: ((t.issuerUID.map (uidV 0x81)).toList ++ (t.subjectUID.map (uidV 0x82)).toList ++
      (t.exts.map fun es => Value.cons 0xa3 [seqV (es.map extV)]).toList))) := by
  simp [tbsV, seqV, List.append_assoc]

theorem decTbs_complete (t : Tbs) (hw : t.WF) : decTbs (tbsV t) = some t := by
  obtain ⟨hver, hsa, hiss, hnb, hna, hsub, hsalg, hskey, hiu, hsu, hex⟩ := hw
  rw [tbs_items]
  simp only [decTbs]
  have hv : decVersion ((if t.version = 0 then [] else [.cons 0xa0 [intV t.version]]) ++
      (intV t.serial :: algV t.sigAlg :: nameV t.issuer :: validityV t.validity :: nameV t.subject ::
        spkiV t.spki :: ((t.issuerUID.map (uidV 0x81)).toList ++ (t.subjectUID.map (uidV 0x82)).toList ++
        (t.exts.map fun es => Value.cons 0xa3 [seqV (es.map extV)]).toList))) =
      some (t.version, intV t.serial :: algV t.sigAlg :: nameV t.issuer :: validityV t.validity ::
        nameV t.subject :: spkiV t.spki :: ((t.issuerUID.map (uidV 0x81)).toList ++
        (t.subjectUID.map (uidV 0x82)).toList ++
        (t.exts.map fun es => Value.cons 0xa3 [seqV (es.map extV)]).toList)) := by
    rw [decVersion_iff]
    by_cases h0 : t.version = 0
    · left; simp only [h0, ↓reduceIte, List.nil_append, true_and]
      intro v r' e; simp only [List.cons.injEq] at e; rw [← e.1]; simp [intV, Value.tag]
    · right; simp only [h0, ↓reduceIte, List.singleton_append, and_true]; omega
  rw [hv]
  simp only
  rw [asInt_intV, (decAlg_iff _ _).mpr ⟨hsa, rfl⟩, (decName_iff _ _).mpr ⟨hiss, rfl⟩,
    (decValidity_iff _ _).mpr ⟨⟨hnb, hna⟩, rfl⟩, (decName_iff _ _).mpr ⟨hsub, rfl⟩,
    (decSpki_iff _ _).mpr ⟨⟨hsalg, hskey⟩, rfl⟩]
  simp only
  have h1 : optF 0x81 (decUid 0x81) ((t.issuerUID.map (uidV 0x81)).toList ++
      (t.subjectUID.map (uidV 0x82)).toList ++
      (t.exts.map fun es => Value.cons 0xa3 [seqV (es.map extV)]).toList) =
      some (t.issuerUID, (t.subjectUID.map (uidV 0x82)).toList ++
        (t.exts.map fun es => Value.cons 0xa3 [seqV (es.map extV)]).toList) := by
    rw [optF_iff]
    cases hi : t.issuerUID with
    | none =>
      left; simp only [Option.map_none, Option.toList_none, List.nil_append, true_and]
      intro v r' e
      have := tail_tags2 t.subjectUID t.exts v r' (by simpa using e)
      omega
    | some b =>
      right; exact ⟨b, uidV 0x81 b, rfl, by simp, rfl, (decUid_iff _ _ _).mpr ⟨(hiu b hi).1, rfl⟩⟩
  rw [h1]
  simp only
  have h2 : optF 0x82 (decUid 0x82) ((t.subjectUID.map (uidV 0x82)).toList ++
      (t.exts.map fun es => Value.cons 0xa3 [seqV (es.map extV)]).toList) =
      some (t.subjectUID, (t.exts.map fun es => Value.cons 0xa3 [seqV (es.map extV)]).toList) := by
    rw [optF_iff]
    cases hs : t.subjectUID with
    | none =>
      left; simp only [Option.map_none, Option.toList_none, List.nil_append, true_and]
      intro v r' e
      have := tail_tags3 t.exts v r' (by simpa using e)
      omega
    | some b =>
      right; exact ⟨b, uidV 0x82 b, rfl, by simp, rfl, (decUid_iff _ _ _).mpr ⟨(hsu b hs).1, rfl⟩⟩
  rw [h2]
  simp only
  have h3 : optF 0xa3 decExts ((t.exts.map fun es => Value.cons 0xa3 [seqV (es.map extV)]).toList) =
      some (t.exts, []) := by
    rw [optF_iff]
    cases he : t.exts with
    | none => left; simp
    | some es =>
      right
      obtain ⟨_, hne, hoid, hnd⟩ := hex es he
      exact ⟨es, _, rfl, by simp, rfl, (decExts_iff _ _).mpr ⟨⟨hne, hoid, hnd⟩, rfl⟩⟩
  rw [h3]
  simp only
  rw [if_pos]
  constructor
  · intro hs
    cases hi : t.issuerUID with
    | some b => exact (hiu b hi).2
    | none =>
      cases hs' : t.subjectUID with
      | some b => exact (hsu b hs').2
      | none => simp [hi, hs'] at hs
  · intro he
    cases hx : t.exts with
    | some es => exact (hex es hx).1
    | none => simp [hx] at he

theorem decTbs_sound (v : Value) (t : Tbs) (h : decTbs v = some t) : t.WF ∧ v = tbsV t := by
  unfold decTbs at h
  split at h
  · rename_i items
    split at h
    · rename_i ver serial alg iss val sub spki rest hv
      split at h
      · rename_i s a i vd sb sp hs ha hi hvd hsb hsp
        split at h
        · rename_i iu rest1 h1
          split at h
          · rename_i su rest2 h2
            split at h
            · rename_i ex h3
              split at h
              · rename_i hc
                cases h
                rw [asInt_iff] at hs; subst hs
                obtain ⟨wa, rfl⟩ := (decAlg_iff _ _).mp ha
                obtain ⟨wi, rfl⟩ := (decName_iff _ _).mp hi
                obtain ⟨⟨wnb, wna⟩, rfl⟩ := (decValidity_iff _ _).mp hvd
                obtain ⟨wsb, rfl⟩ := (decName_iff _ _).mp hsb
                obtain ⟨⟨wsa, wsk⟩, rfl⟩ := (decSpki_iff _ _).mp hsp
                -- the optional fields
                have e3 : rest2 = (ex.map fun es => Value.cons 0xa3 [seqV (es.map extV)]).toList ∧
                    ∀ es, ex = some es → es ≠ [] ∧ (∀ e ∈ es, OidWF e.oid) ∧ (es.map (·.oid)).Nodup := by
                  rcases (optF_iff _ _ _ _ _).mp h3 with ⟨rfl, rfl, _⟩ | ⟨es, w, rfl, rfl, _, hd⟩
                  · exact ⟨rfl, fun _ e => by cases e⟩
                  · obtain ⟨hw, rfl⟩ := (decExts_iff _ _).mp hd
                    exact ⟨rfl, fun _ e => by cases e; exact hw⟩
                have e2 : rest1 = (su.map (uidV 0x82)).toList ++ rest2 ∧ ∀ b, su = some b → b.WF := by
                  rcases (optF_iff _ _ _ _ _).mp h2 with ⟨rfl, rfl, _⟩ | ⟨b, w, rfl, rfl, _, hd⟩
                  · exact ⟨rfl, fun _ e => by cases e⟩
                  · obtain ⟨hw, rfl⟩ := (decUid_iff _ _ _).mp hd
                    exact ⟨rfl, fun _ e => by cases e; exact hw⟩
                have e1 : rest = (iu.map (uidV 0x81)).toList ++ rest1 ∧ ∀ b, iu = some b → b.WF := by
                  rcases (optF_iff _ _ _ _ _).mp h1 with ⟨rfl, rfl, _⟩ | ⟨b, w, rfl, rfl, _, hd⟩
                  · exact ⟨rfl, fun _ e => by cases e⟩
                  · obtain ⟨hw, rfl⟩ := (decUid_iff _ _ _).mp hd
                    exact ⟨rfl, fun _ e => by cases e; exact hw⟩
                obtain ⟨hc1, hc2⟩ := hc
                have hvr : ver ≤ 2 ∧ items = (if ver = 0 then [] else [.cons 0xa0 [intV ver]]) ++
                    (intV s :: algV a :: nameV i :: validityV vd :: nameV sb :: spkiV sp :: rest) := by
                  rcases (decVersion_iff _ _ _).mp hv with ⟨rfl, e, _⟩ | ⟨hn, e⟩
                  · exact ⟨by omega, by simpa using e.symm⟩
                  · refine ⟨by omega, ?_⟩
                    rw [e, if_neg (by omega)]; rfl
                refine ⟨⟨hvr.1, wa, wi, wnb, wna, wsb, wsa, wsk, ?_, ?_, ?_⟩, ?_⟩
                · intro b hb; simp only at hb; refine ⟨e1.2 b hb, hc1 (by simp [hb])⟩
                · intro b hb; simp only at hb; refine ⟨e2.2 b hb, hc1 (by simp [hb])⟩
                · intro es hes; simp only at hes; exact ⟨hc2 (by simp [hes]), e3.2 es hes⟩
                · rw [tbs_items, hvr.2, e1.1, e2.1, e3.1]
                  simp [List.append_assoc]
              · cases h
            · cases h
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

theorem decTbs_iff (v : Value) (t : Tbs) : decTbs v = some t ↔ t.WF ∧ v = tbsV t :=
  ⟨decTbs_sound v t, fun ⟨hw, he⟩ => he ▸ decTbs_complete t hw⟩

theorem decCert_iff (v : Value) (c : Certificate) : decCert v = some c ↔ c.WF ∧ v = certV c := by
  constructor
  · intro h
    unfold decCert at h
    split at h
    · split at h
      · rename_i t a s tb al sg h1 h2 h3
        split at h
        · rename_i heq
          cases h
          obtain ⟨w1, rfl⟩ := (decTbs_iff _ _).mp h1
          obtain ⟨w2, rfl⟩ := (decAlg_iff _ _).mp h2
          obtain ⟨w3, rfl⟩ := (asBits_iff _ _).mp h3
          exact ⟨⟨w1, w2, w3, heq⟩, rfl⟩
        · cases h
      · cases h
    · cases h
  · rintro ⟨⟨w1, w2, w3, heq⟩, rfl⟩
    simp [certV, seqV, decCert, (decTbs_iff _ _).mpr ⟨w1, rfl⟩, (decAlg_iff _ _).mpr ⟨w2, rfl⟩,
      asBits_bitsV _ w3, heq]

/-- The certificate parser on octets. -/
def parseCertificate (s : List Nat) : Option Certificate :=
  match decode s with
  | some v => decCert v
  | none => none

/-- **The certificate parser is sound and complete**: it returns `c` exactly when the input is
    the DER encoding of `c` (no trailing octets), `c` meets RFC 5280's structural rules, and the
    whole value is well-formed DER. -/
theorem parseCertificate_iff (s : List Nat) (c : Certificate) :
    parseCertificate s = some c ↔ c.WF ∧ (certV c).WF ∧ s = (certV c).encode := by
  constructor
  · intro h
    unfold parseCertificate at h
    split at h
    · rename_i v hv
      obtain ⟨hw, rfl⟩ := (decode_iff _ _).mp hv
      obtain ⟨hc, rfl⟩ := (decCert_iff _ _).mp h
      exact ⟨hc, hw, rfl⟩
    · cases h
  · rintro ⟨hc, hw, rfl⟩
    simp [parseCertificate, (decode_iff _ _).mpr ⟨hw, rfl⟩, (decCert_iff _ _).mpr ⟨hc, rfl⟩]

/-- **The signed span.** In an accepted certificate the TBSCertificate's encoding sits right
    after the outer header: the octets are `0x30 ‖ length ‖ tbs ‖ signatureAlgorithm ‖ signature`. -/
theorem parseCertificate_tbs (s : List Nat) (c : Certificate) (h : parseCertificate s = some c) :
    ∃ hdr, s = hdr ++ (tbsV c.tbs).encode ++ (algV c.sigAlg).encode ++ (bitsV c.sig).encode := by
  obtain ⟨_, _, rfl⟩ := (parseCertificate_iff s c).mp h
  refine ⟨0x30 :: encLen (encodeAll [tbsV c.tbs, algV c.sigAlg, bitsV c.sig]).length, ?_⟩
  simp [certV, seqV, encode_cons, encodeAll_cons, encodeAll_nil]

/-! ## Extension values -/

theorem decValue_iff {α : Type} (dec : Value → Option α) (octs : List Nat) (a : α) :
    decValue dec octs = some a ↔ ∃ v, v.WF ∧ octs = v.encode ∧ dec v = some a := by
  unfold decValue
  constructor
  · intro h
    split at h
    · rename_i v hv
      obtain ⟨hw, rfl⟩ := (decode_iff _ _).mp hv
      exact ⟨v, hw, rfl, h⟩
    · cases h
  · rintro ⟨v, hw, rfl, hd⟩
    rw [(decode_iff _ _).mpr ⟨hw, rfl⟩]; exact hd

theorem decBC_iff (v : Value) (b : BCons) : decBC v = some b ↔ v = bcV b := by
  constructor
  · intro h
    unfold decBC at h
    split at h
    · cases h; rfl
    · rename_i x
      split at h
      · rename_i hx; cases h; rw [asBool_iff] at hx; subst hx; rfl
      · cases h
      · rename_i hx
        cases hn : asNat x with
        | none => rw [hn] at h; cases h
        | some n =>
          rw [hn] at h; simp only [Option.map_some, Option.some.injEq] at h; subst h
          rw [asNat_iff] at hn; subst hn; rfl
    · rename_i x y
      split at h
      · rename_i n hx hy
        cases h; rw [asBool_iff] at hx; subst hx; rw [asNat_iff] at hy; subst hy; rfl
      · cases h
    · cases h
  · rintro rfl
    obtain ⟨ca, pl⟩ := b
    cases ca <;> cases pl <;> simp [bcV, seqV, decBC, asBool_boolV, asNat_intV, asBool_intV]

theorem decKU_iff (v : Value) (b : BitStr) : decKU v = some b ↔ KuWF b ∧ v = bitsV b := by
  constructor
  · intro h
    unfold decKU at h
    split at h
    · rename_i b' hb
      split at h
      · rename_i hc
        cases h
        obtain ⟨hw, rfl⟩ := (asBits_iff _ _).mp hb
        exact ⟨⟨hw, hc.1, hc.2⟩, rfl⟩
      · cases h
    · cases h
  · rintro ⟨⟨hw, h1, h2⟩, rfl⟩
    simp [decKU, asBits_bitsV _ hw, h1, h2]

theorem decEKU_iff (v : Value) (l : List (List Nat)) : decEKU v = some l ↔ EkuWF l ∧ v = ekuV l := by
  constructor
  · intro h
    unfold decEKU at h
    split at h
    · obtain ⟨h1, h2⟩ := (mapO_iff asOid oidV OidWF asOid_iff _ _).mp h
      refine ⟨⟨?_, h1⟩, by rw [ekuV, seqV, ← h2]⟩
      intro e; subst e; cases h2
    · cases h
  · rintro ⟨⟨hne, hw⟩, rfl⟩
    cases l with
    | nil => exact absurd rfl hne
    | cons o os =>
      simp only [ekuV, seqV, List.map_cons, decEKU]
      rw [← List.map_cons]
      exact (mapO_iff asOid oidV OidWF asOid_iff _ _).mpr ⟨hw, rfl⟩

theorem decGName_iff (v : Value) (g : GName) : decGName v = some g ↔ g.WF ∧ v = gnV g := by
  constructor
  · intro h
    unfold decGName at h
    split at h
    · rename_i s
      split at h
      · rename_i hs; cases h
        refine ⟨?_, rfl⟩
        simp only [GName.WF]; intro c hc
        have := List.all_eq_true.mp hs c hc; simpa using this
      · cases h
    · rename_i a
      split at h
      · rename_i ha; cases h; exact ⟨ha, rfl⟩
      · cases h
    · split at h
      · rename_i ht; cases h; exact ⟨ht, rfl⟩
      · cases h
  · rintro ⟨hw, rfl⟩
    cases g with
    | dns s =>
      simp only [gnV, decGName]
      rw [if_pos (List.all_eq_true.mpr fun c hc => by simpa using hw c hc)]
    | ip a => simp only [gnV, decGName]; rw [if_pos (by simpa [GName.WF] using hw)]
    | other w =>
      simp only [GName.WF, otherGNTags] at hw
      simp only [gnV, decGName]
      split
      · rename_i s; simp [Value.tag] at hw
      · rename_i a; simp [Value.tag] at hw
      · rw [if_pos (by simpa [otherGNTags] using hw)]

theorem decSAN_iff (v : Value) (l : List GName) : decSAN v = some l ↔ SanWF l ∧ v = sanV l := by
  constructor
  · intro h
    unfold decSAN at h
    split at h
    · obtain ⟨h1, h2⟩ := (mapO_iff decGName gnV GName.WF decGName_iff _ _).mp h
      refine ⟨⟨?_, h1⟩, by rw [sanV, seqV, ← h2]⟩
      intro e; subst e; cases h2
    · cases h
  · rintro ⟨⟨hne, hw⟩, rfl⟩
    cases l with
    | nil => exact absurd rfl hne
    | cons g gs =>
      simp only [sanV, seqV, List.map_cons, decSAN]
      rw [← List.map_cons]
      exact (mapO_iff decGName gnV GName.WF decGName_iff _ _).mpr ⟨hw, rfl⟩

theorem decNcBase_iff (v : Value) (g : GName) : decNcBase v = some g ↔ NcBaseWF g ∧ v = gnV g := by
  constructor
  · intro h
    unfold decNcBase at h
    split at h
    · rename_i s
      split at h
      · rename_i hs; cases h
        refine ⟨?_, rfl⟩
        simp only [NcBaseWF]; intro c hc
        have := List.all_eq_true.mp hs c hc; simpa using this
      · cases h
    · rename_i a
      split at h
      · rename_i ha; cases h; exact ⟨ha, rfl⟩
      · cases h
    · cases h
  · rintro ⟨hw, rfl⟩
    cases g with
    | dns s =>
      simp only [gnV, decNcBase]
      rw [if_pos (List.all_eq_true.mpr fun c hc => by simpa using hw c hc)]
    | ip a => simp only [gnV, decNcBase]; rw [if_pos (by simpa [NcBaseWF] using hw)]
    | other w => exact absurd hw (by simp [NcBaseWF])

theorem decSubtree_iff (v : Value) (g : GName) :
    decSubtree v = some g ↔ NcBaseWF g ∧ v = seqV [gnV g] := by
  constructor
  · intro h
    unfold decSubtree at h
    split at h
    · obtain ⟨hw, rfl⟩ := (decNcBase_iff _ _).mp h; exact ⟨hw, rfl⟩
    · cases h
  · rintro ⟨hw, rfl⟩
    simp [seqV, decSubtree, (decNcBase_iff _ _).mpr ⟨hw, rfl⟩]

theorem decSubtrees_iff (tag : Nat) (v : Value) (l : List GName) :
    decSubtrees tag v = some l ↔ (l ≠ [] ∧ ∀ g ∈ l, NcBaseWF g) ∧ v = subtreesV tag l := by
  have key := mapO_iff decSubtree (fun g => seqV [gnV g]) NcBaseWF decSubtree_iff
  constructor
  · intro h
    unfold decSubtrees at h
    split at h
    · rename_i t x xs
      split at h
      · rename_i ht
        obtain ⟨h1, h2⟩ := (key _ _).mp h
        refine ⟨⟨?_, h1⟩, by rw [subtreesV, ← h2, ht]⟩
        intro e; subst e; cases h2
      · cases h
    · cases h
  · rintro ⟨⟨hne, hw⟩, rfl⟩
    cases l with
    | nil => exact absurd rfl hne
    | cons g gs =>
      simp only [subtreesV, List.map_cons, decSubtrees, ↓reduceIte]
      rw [← List.map_cons (f := fun g => seqV [gnV g])]
      exact (key _ _).mpr ⟨hw, rfl⟩

theorem subtreesV_tag (tag : Nat) (l : List GName) : (subtreesV tag l).tag = tag := rfl

theorem decNC_iff (v : Value) (n : NCons) : decNC v = some n ↔ NConsWF n ∧ v = ncV n := by
  constructor
  · intro h
    unfold decNC at h
    split at h
    · rename_i items
      split at h
      · rename_i p r h1
        split at h
        · rename_i e h2
          split at h
          · rename_i hs
            cases h
            have e2 : r = (e.map (subtreesV 0xa1)).toList ∧
                ∀ l, e = some l → l ≠ [] ∧ ∀ g ∈ l, NcBaseWF g := by
              rcases (optF_iff _ _ _ _ _).mp h2 with ⟨rfl, rfl, _⟩ | ⟨l, w, rfl, rfl, _, hd⟩
              · exact ⟨rfl, fun _ e => by cases e⟩
              · obtain ⟨hw, rfl⟩ := (decSubtrees_iff _ _ _).mp hd
                exact ⟨rfl, fun _ e => by cases e; exact hw⟩
            have e1 : items = (p.map (subtreesV 0xa0)).toList ++ r ∧
                ∀ l, p = some l → l ≠ [] ∧ ∀ g ∈ l, NcBaseWF g := by
              rcases (optF_iff _ _ _ _ _).mp h1 with ⟨rfl, rfl, _⟩ | ⟨l, w, rfl, rfl, _, hd⟩
              · exact ⟨rfl, fun _ e => by cases e⟩
              · obtain ⟨hw, rfl⟩ := (decSubtrees_iff _ _ _).mp hd
                exact ⟨rfl, fun _ e => by cases e; exact hw⟩
            refine ⟨⟨by simpa using hs, e1.2, e2.2⟩, ?_⟩
            rw [ncV, seqV, e1.1, e2.1]
          · cases h
        · cases h
      · cases h
    · cases h
  · rintro ⟨⟨hs, hp, he⟩, rfl⟩
    obtain ⟨p, e⟩ := n
    simp only [ncV, seqV, decNC]
    have h1 : optF 0xa0 (decSubtrees 0xa0) ((p.map (subtreesV 0xa0)).toList ++ (e.map (subtreesV 0xa1)).toList)
        = some (p, (e.map (subtreesV 0xa1)).toList) := by
      rw [optF_iff]
      cases p with
      | none =>
        left; refine ⟨rfl, by simp, ?_⟩
        intro w r' h; cases e <;> simp at h; rw [← h.1]; simp [subtreesV, Value.tag]
      | some l =>
        right; exact ⟨l, _, rfl, by simp, rfl, (decSubtrees_iff _ _ _).mpr ⟨hp l rfl, rfl⟩⟩
    rw [h1]
    simp only
    have h2 : optF 0xa1 (decSubtrees 0xa1) ((e.map (subtreesV 0xa1)).toList) = some (e, []) := by
      rw [optF_iff]
      cases e with
      | none => left; simp
      | some l => right; exact ⟨l, _, rfl, by simp, rfl, (decSubtrees_iff _ _ _).mpr ⟨he l rfl, rfl⟩⟩
    rw [h2]
    simp only
    rw [if_pos (by simpa using hs)]

end LeanTLS.Der
