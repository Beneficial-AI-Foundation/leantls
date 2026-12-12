import LeanTLS.Spec.X509Props
/-!
# Path building uses the whole certificate pool, in any order (RFC 8446 §4.4.2)

"all implementations SHOULD be prepared to handle potentially extraneous certificates and
arbitrary orderings from any TLS version, with the exception of the end-entity certificate which
MUST be first."

`chainOk_complete`: if some distinct certificates of the pool, taken at any positions (`js`, a
list of distinct indices), form a valid path from the leaf to a trust anchor (`PathUp`, the
relation `chainOk_sound` concludes), then `chainOk` accepts. Together with `chainOk_sound`, the
search succeeds exactly when the pool holds a path, whatever the order of the certificates and
whatever other certificates the pool holds. `validate_complete` lifts this to the certificate
list the server sent: the leaf first, then any certificates among the first `maxPool` (8) after
it.
-/
namespace LeanTLS.X509

theorem ncOk_complete (ca leaf : Cert) (h : NcOk ca leaf) : ncOk ca leaf = true := by
  simp only [ncOk, dnsNameOk, ipNameOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    List.isEmpty_iff, Bool.not_eq_true', List.any_eq_false, List.any_eq_true]
  refine ⟨fun n hn => ⟨?_, ?_⟩, fun a ha => ⟨?_, ?_⟩⟩
  · by_cases he : ca.ncPermDns = []
    · exact .inl he
    · obtain ⟨b, hb, hw⟩ := h.dnsPermitted n hn he
      exact .inr ⟨b, hb, (dnsWithin_iff _ _).2 hw⟩
  · intro b hb
    obtain ⟨h1, h2⟩ := h.dnsExcluded n hn b hb
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true]
    refine ⟨?_, ?_⟩
    · cases e : dnsWithin (labels b) (labels n)
      · rfl
      · exact absurd ((dnsWithin_iff _ _).1 e) h1
    · cases e : wildReaches (labels b) (labels n)
      · rfl
      · exact absurd ((wildReaches_iff _ _).1 e) h2
  · by_cases he : ca.ncPermIp = []
    · exact .inl he
    · obtain ⟨b, hb, hw⟩ := h.ipPermitted a ha he
      exact .inr ⟨b, hb, (ipWithin_iff _ _).2 hw⟩
  · intro b hb
    cases e : ipWithin b a
    · simp
    · exact absurd ((ipWithin_iff _ _).1 e) (h.ipExcluded a ha b hb)

theorem issuerOk_complete (now : Int) (leaf i : Cert) (h : CaValid now leaf i) :
    issuerOk now i = true := by
  simp only [issuerOk, timeOk, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff]
  refine ⟨⟨⟨⟨⟨h.notBefore, h.notAfter⟩, h.noUnknownCritical⟩, h.isCA⟩, ?_⟩, ?_⟩
  · cases hk : i.keyUsage with
    | none => rfl
    | some ku => simpa using h.keyCertSign ku hk
  · cases he : i.ekuServerAuth with
    | none => rfl
    | some b => cases b
                · exact absurd he h.serverAuth
                · rfl

theorem issues_complete (now : Int) (leaf i c : Cert) (h1 : Der.NameMatch i.subjectName c.issuerName)
    (h2 : signedBy c i.key = true) (h3 : CaValid now leaf i) : issues now leaf i c = true := by
  simp only [issues, Bool.and_eq_true]
  exact ⟨⟨⟨(Der.nameMatch_iff _ _).2 h1, issuerOk_complete now leaf i h3⟩,
    ncOk_complete i leaf h3.nameConstraints⟩, h2⟩

theorem all_ncOk_complete {i : Cert} {path : List Cert} (h : ∀ x ∈ path, NcOk i x) :
    path.all (ncOk i ·) = true := by
  simp only [List.all_eq_true]
  exact fun x hx => ncOk_complete i x (h x hx)

section search
variable (roots pool : List Cert) (now : Int) (leaf : Cert)

/-- **Completeness of the depth-first search.** From a node `c` holding `cert` (with `below` under
it), a path continuing through the distinct pool positions `js` (none on the current path) to a
trust anchor is found when the fuel exceeds its length. -/
theorem dfs_complete : ∀ (js : List Nat) (fuel c : Nat) (onPath : List Nat) (cert : Cert)
    (below : List Cert),
    (leaf :: pool)[c]? = some cert → (∀ j ∈ js, j < pool.length) →
    (∀ j ∈ js, j + 1 ∉ onPath) → js.Nodup → js.length < fuel →
    PathUp roots now leaf below cert below.length (js.map (pool.getD · default)) →
    dfs roots pool (edgeMatrix now leaf pool) (topV roots pool leaf) (rootV roots pool now leaf)
      fuel c onPath (cert :: below) = true := by
  intro js
  induction js with
  | nil =>
    intro fuel c onPath cert below hcert _ _ _ hf hp
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    obtain ⟨r, hr, hor⟩ := hp
    simp only [dfs, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    rcases hor with he | ⟨hn, hs, hv, hnc⟩
    · refine .inl (.inl ?_)
      simp only [topV, List.getD_eq_getElem?_getD, List.getElem?_map, hcert, Option.map_some,
        Option.getD_some, List.any_eq_true, beq_iff_eq]
      exact ⟨r, hr, he⟩
    · refine .inl (.inr ?_)
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hr
      refine ⟨k, hk, ?_, ?_⟩
      · simp only [rootV, rootRow, List.getD_eq_getElem?_getD, List.getElem?_map, hcert,
          Option.map_some, Option.getD_some, hk, List.getElem?_eq_getElem, Option.getD_some]
        exact issues_complete now leaf _ cert hn hs hv
      · have e : roots.getD k default = roots[k] := by
          simp [List.getD_eq_getElem?_getD, hk]
        rw [e]
        exact all_ncOk_complete hnc
  | cons j js ih =>
    intro fuel c onPath cert below hcert hlt hoff hnd hf hp
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by simp at hf; omega⟩
    obtain ⟨hiv, hnc, hrest⟩ := hp
    simp only [dfs, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true]
    refine .inr ⟨j, hlt j (by simp), ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
    · cases e : onPath.contains (j + 1)
      · rfl
      · exact absurd (by simpa using e) (hoff j (by simp))
    · simp only [pathLenOk, List.length_cons, Nat.add_sub_cancel]
      cases hpl : (pool.getD j default).pathLen with
      | none => rfl
      | some pl => simpa using hiv.pathLen pl hpl
    · simp only [edgeMatrix, List.getD_eq_getElem?_getD, List.getElem?_map, hcert,
        Option.map_some, Option.getD_some, hlt j (by simp), List.getElem?_eq_getElem]
      have e : pool.getD j default = pool[j]'(hlt j (by simp)) := by
        simp [List.getD_eq_getElem?_getD, hlt j (by simp)]
      rw [← e]
      exact issues_complete now leaf _ cert hiv.name hiv.signature hiv.valid
    · exact all_ncOk_complete hnc
    · have hj : j < pool.length := hlt j (by simp)
      apply ih f (j + 1) ((j + 1) :: onPath) (pool.getD j default) (cert :: below)
      · simp [List.getD_eq_getElem?_getD, hj]
      · exact fun j' h' => hlt j' (by simp [h'])
      · intro j' h' hm
        simp only [List.mem_cons] at hm
        rcases hm with e | e
        · have : j' = j := by omega
          subst this; exact (List.nodup_cons.1 hnd).1 h'
        · exact hoff j' (by simp [h']) e
      · exact (List.nodup_cons.1 hnd).2
      · simp at hf; omega
      · simpa using hrest

/-- **Row 156: `chainOk` accepts whenever distinct certificates of the pool, at any positions,
form a valid path from the leaf to a trust anchor** (extraneous certificates and any order). -/
theorem chainOk_complete (js : List Nat) (hlt : ∀ j ∈ js, j < pool.length) (hnd : js.Nodup)
    (hp : PathUp roots now leaf [] leaf 0 (js.map (pool.getD · default))) :
    chainOk roots pool now leaf = true := by
  unfold chainOk
  apply dfs_complete roots pool now leaf js (pool.length + 1) 0 [0] leaf [] rfl hlt
  · intro j _ h; simp at h
  · exact hnd
  · have := List.Nodup.length_le_of_subset (l₂ := List.range pool.length) hnd
      (fun j hj => List.mem_range.2 (hlt j hj))
    simp only [List.length_range] at this
    omega
  · exact hp

end search

/-- `validate` accepts a chain whose leaf (first) passes its own checks when distinct certificates
among the next `maxPool` it sent, in any order and among any others, form a valid path. -/
theorem validate_complete (roots : List Cert) (chain : List ByteArray) (host : String) (now : Int)
    (leafDer : ByteArray) (leaf : Cert) (h0 : chain.head? = some leafDer)
    (hp : parse leafDer = .ok leaf) (hl : leafProblem leaf host now = none) (js : List Nat)
    (hlt : ∀ j ∈ js, j < (poolOf chain).length) (hnd : js.Nodup)
    (hpath : PathUp roots now leaf [] leaf 0 (js.map ((poolOf chain).getD · default))) :
    validate roots chain host now = .ok leaf := by
  unfold validate
  rw [h0]
  simp only [hp, hl, chainOk_complete roots (poolOf chain) now leaf js hlt hnd hpath, ↓reduceIte]

end LeanTLS.X509
