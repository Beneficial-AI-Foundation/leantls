import LeanTLS.X509
/-!
# X.509: what `validate` guarantees (∀-theorems, kernel-checked)

* `hostMatches_iff`: the exact hostname rule (RFC 6125 §6.4.3 as implemented), stated on the
  normalised names (`normName`: ASCII-lowercased, one trailing `.` removed). A name matches a
  host iff
  - the name has no `*` label and no empty label, and both normalise to the same characters; or
  - the name is `*.rest`, `rest` has at least two labels, none of them `*` or empty, and the
    host is one non-empty label (no `.`) followed by `.rest`.
  There is no IDN special case: A-labels (`xn--…`) are compared as ASCII. IP hosts are not
  compared with dNSName entries at all (`nameOk`, `NameOk`): an IP address host matches only an
  iPAddress entry with the same bytes.
* `ValidPath roots now host chain leaf`: RFC 5280 §6.1 as implemented. The leaf is the first
  certificate sent, parses, is in its validity period, has no unknown critical extension,
  names the host (`NameOk`), allows serverAuth and, if it has keyUsage, digitalSignature; and there are intermediates `i₁ … iₖ` (k ≤ 8), each one
  of the certificates the server sent, such that every certificate is signed by the next one's
  key with matching names, every `iⱼ` is a CA (`cA=TRUE`, `keyCertSign` if `keyUsage` is present)
  in its validity period without unknown critical extensions and with
  `pathLenConstraint ≥ j - 1` (the number of intermediates below it), and the top certificate
  is a trusted root or is signed by a trusted root's key.
* `validate_sound`: `validate roots chain host now = .ok leaf → ValidPath roots now host chain leaf`.
* `pathLen_at`: in such a path the CA at position `k` (k intermediates below it) has
  `pathLen ≥ k` if it has one.
* `validate_sigChecks`: path building does at most `9 · (8 + roots.length)` signature checks,
  whatever the server sends; `search` gets no certificates or keys (only Booleans and
  pathLen values) and recurses on a fuel of at most 9.

Signature verification (`signedBy`) is used as a black box: these theorems say *which*
signatures were checked, not that RSA/ECDSA verification is correct.
-/
namespace LeanTLS.X509

/-! ## hostname matching -/

/-- The label-level rule. -/
def LabelsMatch (ps hs : List String) : Prop :=
  ("*" ∉ ps ∧ "" ∉ ps ∧ hs = ps) ∨
  (∃ x rest, ps = "*" :: rest ∧ hs = x :: rest ∧ x ≠ "" ∧ 2 ≤ rest.length ∧ "*" ∉ rest ∧ "" ∉ rest)

theorem plainMatch_iff (ps hs : List String) :
    plainMatch ps hs = true ↔ "*" ∉ ps ∧ "" ∉ ps ∧ hs = ps := by
  simp only [plainMatch, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
    decide_eq_false_iff_not, beq_iff_eq]
  exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c.symm⟩, fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c.symm⟩⟩

/-- **`matchLabels` is exactly `LabelsMatch`.** -/
theorem matchLabels_iff (ps hs : List String) : matchLabels ps hs = true ↔ LabelsMatch ps hs := by
  cases ps with
  | nil => simp [matchLabels, plainMatch_iff, LabelsMatch]
  | cons p rest =>
    by_cases hp : p = "*"
    · subst hp
      cases hs with
      | nil => simp [matchLabels, LabelsMatch]
      | cons h hrest =>
        simp only [matchLabels, ↓reduceIte, Bool.and_eq_true, bne_iff_ne, ne_eq,
          decide_eq_true_eq, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not,
          beq_iff_eq]
        unfold LabelsMatch
        constructor
        · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
          exact .inr ⟨h, rest, rfl, by rw [h5], h1, h2, h3, h4⟩
        · rintro (⟨h1, -, -⟩ | ⟨x, r, hr, hh, hx, hl, hs, he⟩)
          · exact absurd (by simp) h1
          · simp only [List.cons.injEq, true_and] at hr hh
            obtain ⟨rfl, rfl⟩ := hh
            subst hr
            exact ⟨⟨⟨⟨hx, hl⟩, hs⟩, he⟩, rfl⟩
    · simp [matchLabels, hp, plainMatch_iff, LabelsMatch]

/-- No piece of `splitOn c` contains `c`. -/
theorem not_mem_of_mem_splitOn (c : Char) :
    ∀ (xs : List Char) (l : List Char), l ∈ xs.splitOn c → c ∉ l := by
  intro xs
  induction xs with
  | nil => intro l hl; simp at hl; subst hl; simp
  | cons hd tl ih =>
    intro l hl
    rw [List.splitOn_cons_eq_ite_modifyHead] at hl
    split at hl
    · simp only [List.mem_cons] at hl
      rcases hl with rfl | hl
      · simp
      · exact ih l hl
    · rename_i hne
      have hne' : hd ≠ c := fun h => by simp [h] at hne
      have hsp := List.splitOn_ne_nil c tl
      revert ih hl
      generalize tl.splitOn c = ls at *
      cases ls with
      | nil => exact absurd rfl hsp
      | cons l0 ls =>
        intro ih hl
        simp only [List.modifyHead_cons, List.mem_cons] at hl
        rcases hl with rfl | hl
        · simp only [List.mem_cons, not_or]
          exact ⟨fun h => hne' h.symm, ih l0 (by simp)⟩
        · exact ih l (by simp [hl])

theorem ofList_inj {a b : List Char} : String.ofList a = String.ofList b ↔ a = b :=
  ⟨fun h => by simpa using congrArg String.toList h, fun h => h ▸ rfl⟩

theorem ofList_eq_iff {a : List Char} {s : String} : String.ofList a = s ↔ a = s.toList :=
  ⟨fun h => by rw [← h]; simp, fun h => by rw [h]; simp⟩

theorem mem_map_ofList {L : List (List Char)} {s : String} :
    s ∈ L.map String.ofList ↔ s.toList ∈ L := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩; simpa using ha
  · intro h; exact ⟨_, h, by simp⟩

theorem star_toList : "*".toList = ['*'] := by decide
theorem empty_toList : "".toList = [] := by decide

/-- The host-level rule, on normalised names (see the module docstring). -/
def NameMatches (pattern host : String) : Prop :=
  (['*'] ∉ (normName pattern).splitOn '.' ∧ [] ∉ (normName pattern).splitOn '.' ∧
      normName host = normName pattern) ∨
  (∃ x rest : List Char,
      normName pattern = '*' :: '.' :: rest ∧ normName host = x ++ '.' :: rest ∧
      x ≠ [] ∧ '.' ∉ x ∧ 2 ≤ (rest.splitOn '.').length ∧
      ['*'] ∉ rest.splitOn '.' ∧ [] ∉ rest.splitOn '.')

/-- **The hostname rule, exactly.** `hostMatches` accepts a (pattern, host) pair iff
    `NameMatches` holds. In particular `*.example.com` matches `www.example.com` and nothing
    outside `example.com`, and a name without wildcard matches only itself, ignoring ASCII case
    and one trailing dot. -/
theorem hostMatches_iff (pattern host : String) :
    hostMatches pattern host = true ↔ NameMatches pattern host := by
  unfold hostMatches labels NameMatches
  rw [matchLabels_iff]
  generalize hP : normName pattern = P
  generalize hH : normName host = H
  have inj : ∀ (A B : List (List Char)), A.map String.ofList = B.map String.ofList ↔ A = B :=
    fun A B => List.map_inj_right (fun _ _ h => ofList_inj.1 h)
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨x, rest, h1, h2, hx, hl, hs, he⟩)
    · left
      rw [mem_map_ofList, star_toList] at h1
      rw [mem_map_ofList, empty_toList] at h2
      refine ⟨h1, h2, ?_⟩
      rw [← List.intercalate_splitOn (xs := H) '.', ← List.intercalate_splitOn (xs := P) '.',
        (inj _ _).1 h3]
    · right
      -- P.splitOn = a :: R, H.splitOn = b :: R
      obtain ⟨a, R, hA, ha, hR⟩ : ∃ a R, P.splitOn '.' = a :: R ∧ String.ofList a = "*" ∧
          R.map String.ofList = rest := by
        revert h1; cases P.splitOn '.' with
        | nil => simp
        | cons a R => intro h; simp only [List.map_cons, List.cons.injEq] at h; exact ⟨a, R, rfl, h⟩
      obtain ⟨b, R', hB, hb, hR'⟩ : ∃ b R', H.splitOn '.' = b :: R' ∧ String.ofList b = x ∧
          R'.map String.ofList = rest := by
        revert h2; cases H.splitOn '.' with
        | nil => simp
        | cons b R' => intro h; simp only [List.map_cons, List.cons.injEq] at h; exact ⟨b, R', rfl, h⟩
      have hRR : R' = R := (inj _ _).1 (hR'.trans hR.symm)
      subst hRR
      rw [ofList_eq_iff, star_toList] at ha
      subst ha
      have hRne : R' ≠ [] := by rintro rfl; simp at hR; subst hR; simp at hl
      have hdot : ∀ l ∈ R', '.' ∉ l := fun l hl =>
        not_mem_of_mem_splitOn '.' P l (by rw [hA]; exact List.mem_cons_of_mem _ hl)
      refine ⟨b, [ '.' ].intercalate R', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [← List.intercalate_splitOn (xs := P) '.', hA, List.intercalate_cons_of_ne_nil hRne]
        simp
      · rw [← List.intercalate_splitOn (xs := H) '.', hB, List.intercalate_cons_of_ne_nil hRne]
        simp
      · rintro rfl; apply hx; rw [← hb]
      · exact not_mem_of_mem_splitOn '.' H b (by rw [hB]; simp)
      · rw [List.splitOn_intercalate '.' hdot hRne]; rw [← hR] at hl; simpa using hl
      · rw [List.splitOn_intercalate '.' hdot hRne]
        rw [← hR, mem_map_ofList, star_toList] at hs; exact hs
      · rw [List.splitOn_intercalate '.' hdot hRne]
        rw [← hR, mem_map_ofList, empty_toList] at he; exact he
  · rintro (⟨h1, h2, h3⟩ | ⟨x, rest, h1, h2, hx, hxd, hl, hs, he⟩)
    · left
      refine ⟨?_, ?_, by rw [h3]⟩
      · rw [mem_map_ofList, star_toList]; exact h1
      · rw [mem_map_ofList, empty_toList]; exact h2
    · right
      have hA : P.splitOn '.' = ['*'] :: rest.splitOn '.' := by
        rw [h1]
        exact List.splitOn_append_cons_self_of_not_mem (xs := ['*']) (by decide) rest
      have hB : H.splitOn '.' = x :: rest.splitOn '.' := by
        rw [h2]; exact List.splitOn_append_cons_self_of_not_mem hxd rest
      refine ⟨String.ofList x, (rest.splitOn '.').map String.ofList, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hA]; simp only [List.map_cons]
      · rw [hB]; simp
      · rw [ne_eq, ofList_eq_iff, empty_toList]; exact hx
      · simpa using hl
      · rw [mem_map_ofList, star_toList]; exact hs
      · rw [mem_map_ofList, empty_toList]; exact he

/-! ## path validation -/

/-- `c` is a trusted root itself, or a trusted root with `c`'s issuer name signed it. -/
def Anchored (roots : List Cert) (c : Cert) : Prop :=
  ∃ r ∈ roots, r.der = c.der ∨ (r.subject = c.issuer ∧ signedBy c r.key = true)

/-- `ca` legitimately issued `child`, where `depth` intermediates lie below `ca` in the path. -/
structure IssuerValid (now : Int) (child ca : Cert) (depth : Nat) : Prop where
  name : ca.subject = child.issuer
  signature : signedBy child ca.key = true
  isCA : ca.isCA = true
  keyCertSign : ∀ ku, ca.keyUsage = some ku → ku &&& KU_KEY_CERT_SIGN ≠ 0
  pathLen : ∀ pl, ca.pathLen = some pl → depth ≤ pl
  notBefore : ca.notBefore ≤ now
  notAfter : now ≤ ca.notAfter
  noUnknownCritical : ca.unknownCritical = []

/-- `PathUp roots now c d [i₁, …, iₖ]`: `i₁` issued `c` (with `d` intermediates below `i₁`),
    `i₂` issued `i₁`, …, and the top certificate is `Anchored`. -/
def PathUp (roots : List Cert) (now : Int) : Cert → Nat → List Cert → Prop
  | c, _, [] => Anchored roots c
  | c, d, i :: is => IssuerValid now c i d ∧ PathUp roots now i (d + 1) is

/-- The leaf names the host: an IP address host (`IP.hostIP host = some ip`) by an iPAddress
    entry with exactly those bytes; any other host is not an IP literal and matches a dNSName
    entry by the RFC 6125 rule (`NameMatches`). -/
def NameOk (leaf : Cert) (host : String) : Prop :=
  (∀ ip, IP.hostIP host = some ip → ip ∈ leaf.ipAddrs) ∧
  (IP.hostIP host = none → IP.isIPLiteral host = false ∧ ∃ n ∈ leaf.dnsNames, NameMatches n host)

theorem nameOk_sound (leaf : Cert) (host : String) (h : nameOk leaf host = true) :
    NameOk leaf host := by
  unfold nameOk at h
  split at h
  · rename_i ip hip
    refine ⟨fun ip' h' => ?_, fun hn => by rw [hip] at hn; cases hn⟩
    rw [hip] at h'; cases h'; simpa using h
  · rename_i hip
    simp only [Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true] at h
    obtain ⟨h1, n, hn, hm⟩ := h
    refine ⟨fun ip' h' => (by rw [hip] at h'; cases h'), fun _ => ⟨h1, n, hn, (hostMatches_iff n host).1 hm⟩⟩

/-- What the leaf itself must satisfy. -/
structure LeafValid (now : Int) (host : String) (leaf : Cert) : Prop where
  notBefore : leaf.notBefore ≤ now
  notAfter : now ≤ leaf.notAfter
  noUnknownCritical : leaf.unknownCritical = []
  host : NameOk leaf host
  serverAuth : leaf.ekuServerAuth ≠ some false
  digitalSignature : ∀ ku, leaf.keyUsage = some ku → ku &&& KU_DIGITAL_SIGNATURE ≠ 0

/-- **RFC 5280 §6.1 path validation as implemented** (see the module docstring). -/
def ValidPath (roots : List Cert) (now : Int) (host : String) (chain : List ByteArray)
    (leaf : Cert) : Prop :=
  ∃ leafDer, chain.head? = some leafDer ∧ parse leafDer = .ok leaf ∧ LeafValid now host leaf ∧
    ∃ ints : List Cert, ints.length ≤ maxPool ∧
      (∀ x ∈ ints, ∃ d ∈ chain.drop 1, parse d = .ok x) ∧ PathUp roots now leaf 0 ints

/-- **pathLenConstraint, RFC 5280 §4.2.1.9**: the CA at position `k` of a path (with `d + k`
    intermediates below it) has `pathLen ≥ d + k` if it has one. -/
theorem pathLen_at (roots : List Cert) (now : Int) :
    ∀ (ints : List Cert) (c : Cert) (d : Nat), PathUp roots now c d ints →
      ∀ (k : Nat) (hk : k < ints.length) (pl : Nat), ints[k].pathLen = some pl → d + k ≤ pl := by
  intro ints
  induction ints with
  | nil => intro _ _ _ k hk; simp at hk
  | cons i is ih =>
    intro c d h k hk pl hpl
    cases k with
    | zero => simpa using h.1.pathLen pl hpl
    | succ k =>
      have := ih i (d + 1) h.2 k (by simpa using hk) pl hpl
      omega

theorem issues_sound (now : Int) (i c : Cert) (d : Nat) (h : issues now i c = true)
    (hp : pathLenOk i.pathLen d = true) : IssuerValid now c i d := by
  simp only [issues, issuerOk, timeOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
    List.isEmpty_iff] at h
  obtain ⟨⟨h1, ⟨⟨⟨⟨h2, h3⟩, h4⟩, h5⟩, h6⟩⟩, h7⟩ := h
  refine ⟨h1, h7, h5, ?_, ?_, h2, h3, h4⟩
  · intro ku hku; rw [hku] at h6; simpa using h6
  · intro pl hpl; rw [pathLenOk, hpl] at hp; simpa using hp

theorem anchored_sound (roots : List Cert) (c : Cert) (h : anchored roots c = true) :
    Anchored roots c := by
  simp only [anchored, rootRow, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, List.mem_map,
    id_eq] at h
  rcases h with ⟨r, hr, he⟩ | ⟨b, ⟨r, hr, hb⟩, rfl⟩
  · exact ⟨r, hr, .inl he⟩
  · simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact ⟨r, hr, .inr hb⟩

section search
variable (roots pool : List Cert) (now : Int) (leaf : Cert)

/-- Search invariant: node `c` reached at `depth` has a path from the leaf below it, so any
    valid continuation above it gives a full path. -/
def Reach (c depth : Nat) : Prop :=
  ∀ cert, (leaf :: pool)[c]? = some cert →
    ∀ tail : List Cert, (∀ x ∈ tail, x ∈ pool) → PathUp roots now cert depth tail →
      ∃ full : List Cert, full.length = depth + tail.length ∧ (∀ x ∈ full, x ∈ pool) ∧
        PathUp roots now leaf 0 full

theorem search_sound (fuel : Nat) : ∀ (frontier seen : List Nat) (depth : Nat),
    (∀ c ∈ frontier, Reach roots pool now leaf c depth) → depth + fuel ≤ pool.length + 1 →
    search (pool.map (·.pathLen)) (edgeMatrix now leaf pool) ((leaf :: pool).map (anchored roots))
      fuel frontier seen depth = true →
    ∃ full : List Cert, full.length ≤ pool.length ∧ (∀ x ∈ full, x ∈ pool) ∧
      PathUp roots now leaf 0 full := by
  induction fuel with
  | zero => intro _ _ _ _ _ h; simp [search] at h
  | succ fuel ih =>
    intro frontier seen depth hR hd h
    simp only [search, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨c, hc, ha⟩ | ⟨_, h⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_map] at ha
      cases hcert : (leaf :: pool)[c]? with
      | none => simp [hcert] at ha
      | some cert =>
        simp only [hcert, Option.map_some, Option.getD_some] at ha
        obtain ⟨full, hl, hm, hp⟩ := hR c hc cert hcert [] (by simp) (anchored_sound roots cert ha)
        exact ⟨full, by simp at hl; omega, hm, hp⟩
    · refine ih _ _ _ ?_ (by omega) h
      intro c' hc'
      simp only [List.mem_filterMap, List.mem_range, List.length_map, Option.ite_none_right_eq_some,
        Option.some.injEq, Bool.not_eq_true'] at hc'
      obtain ⟨j, hj, ⟨⟨_, hpl⟩, c, hc, he⟩, rfl⟩ := hc'
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hj] at hpl
      simp only [Option.map_some, Option.getD_some] at hpl
      obtain ⟨cert, hcert, he⟩ : ∃ cert, (leaf :: pool)[c]? = some cert ∧
          issues now pool[j] cert = true := by
        simp only [edgeMatrix, List.getD_eq_getElem?_getD, List.getElem?_map] at he
        cases hcert : (leaf :: pool)[c]? with
        | none => simp [hcert] at he
        | some cert =>
          refine ⟨cert, rfl, ?_⟩
          simpa [hcert, List.getElem?_eq_getElem hj] using he
      · intro cert' hcert' tail htail hpath
        simp only [List.getElem?_cons_succ, List.getElem?_eq_getElem hj, Option.some.injEq] at hcert'
        subst hcert'
        have hiv := issues_sound now pool[j] cert depth he hpl
        obtain ⟨full, hl, hm, hp⟩ := hR c hc cert hcert (pool[j] :: tail)
          (by intro x hx; simp only [List.mem_cons] at hx
              rcases hx with rfl | hx
              · exact List.getElem_mem hj
              · exact htail x hx)
          ⟨hiv, hpath⟩
        exact ⟨full, by simp at hl; omega, hm, hp⟩

theorem chainOk_sound (h : chainOk roots pool now leaf = true) :
    ∃ full : List Cert, full.length ≤ pool.length ∧ (∀ x ∈ full, x ∈ pool) ∧
      PathUp roots now leaf 0 full := by
  refine search_sound roots pool now leaf _ [0] [0] 0 ?_ (by omega) h
  intro c hc cert hcert tail _ hp
  simp only [List.mem_singleton] at hc
  subst hc
  simp only [List.getElem?_cons_zero, Option.some.injEq] at hcert
  subst hcert
  exact ⟨tail, by simp, by assumption, hp⟩

end search

theorem poolOf_length (chain : List ByteArray) : (poolOf chain).length ≤ maxPool := by
  unfold poolOf
  calc _ ≤ ((chain.drop 1).take maxPool).length := List.length_filterMap_le _ _
    _ ≤ maxPool := List.length_take_le _ _

theorem mem_poolOf {chain : List ByteArray} {x : Cert} (h : x ∈ poolOf chain) :
    ∃ d ∈ chain.drop 1, parse d = .ok x := by
  unfold poolOf at h
  rw [List.mem_filterMap] at h
  obtain ⟨d, hd, hx⟩ := h
  refine ⟨d, List.mem_of_mem_take hd, ?_⟩
  cases hp : parse d with
  | error e => simp [hp, Except.toOption] at hx
  | ok c => simp [hp, Except.toOption] at hx; rw [hx]

/-- The checks `validate` makes, unfolded. -/
theorem validate_ok {roots : List Cert} {chain : List ByteArray} {host : String} {now : Int}
    {leaf : Cert} (h : validate roots chain host now = .ok leaf) :
    ∃ leafDer, chain.head? = some leafDer ∧ parse leafDer = .ok leaf ∧
      leafProblem leaf host now = none ∧ chainOk roots (poolOf chain) now leaf = true := by
  unfold validate at h
  split at h
  · cases h
  · rename_i leafDer hd
    split at h
    · cases h
    · rename_i l hp
      split at h
      · cases h
      · rename_i hl
        split at h
        · rename_i hc
          cases h
          exact ⟨leafDer, hd, hp, hl, hc⟩
        · cases h

/-- **Soundness of path validation.** Every chain `validate` accepts is a `ValidPath`: signed
    up to a trusted root, every issuer a CA with `keyCertSign` (where present) inside its
    validity period, pathLen respected, no unknown critical extension, leaf names `host` (an IP
    host by an iPAddress entry only), allows serverAuth and digitalSignature. -/
theorem validate_sound (roots : List Cert) (chain : List ByteArray) (host : String) (now : Int)
    (leaf : Cert) (h : validate roots chain host now = .ok leaf) :
    ValidPath roots now host chain leaf := by
  obtain ⟨leafDer, hd, hp, hl, h5⟩ := validate_ok h
  obtain ⟨h1, h2, h3, h4, h6⟩ := leafProblem_none leaf host now hl
  obtain ⟨full, hlen, hm, hpath⟩ := chainOk_sound roots (poolOf chain) now leaf h5
  refine ⟨leafDer, hd, hp, ?_, full, Nat.le_trans hlen (poolOf_length chain),
    fun x hx => mem_poolOf (hm x hx), hpath⟩
  simp only [timeOk, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h1 h2
  refine ⟨h1.1, h1.2, h2, nameOk_sound leaf host h3, ?_, ?_⟩
  · intro hf; rw [hf] at h4; simp at h4
  · intro ku hku; rw [hku] at h6; simpa using h6

/-- **pathLen in accepted chains**: if `validate` accepts, there is a path whose CA at
    position `k` (k intermediates below it) has `pathLen ≥ k` whenever it has a pathLen. -/
theorem validate_pathLen (roots : List Cert) (chain : List ByteArray) (host : String) (now : Int)
    (leaf : Cert) (h : validate roots chain host now = .ok leaf) :
    ∃ ints : List Cert, PathUp roots now leaf 0 ints ∧
      ∀ (k : Nat) (hk : k < ints.length) (pl : Nat), ints[k].pathLen = some pl → k ≤ pl := by
  obtain ⟨_, _, _, _, ints, _, _, hp⟩ := validate_sound roots chain host now leaf h
  exact ⟨ints, hp, fun k hk pl hpl => by simpa using pathLen_at roots now ints leaf 0 hp k hk pl hpl⟩

/-- **pathLenOk is the RFC 5280 rule** (`depth ≤ pathLen`, not `depth ≤ pathLen + 1`). -/
theorem pathLenOk_iff (pl : Option Nat) (depth : Nat) :
    pathLenOk pl depth = true ↔ ∀ n, pl = some n → depth ≤ n := by
  cases pl <;> simp [pathLenOk]

/-! ## work bound -/

/-- The number of signature verifications path building can do: one per entry of
    `edgeMatrix` and one per entry of each `rootRow`. These are the only places `signedBy` is
    called during path building; `search` takes only Booleans. -/
def sigChecks (roots pool : List Cert) (now : Int) (leaf : Cert) : Nat :=
  ((edgeMatrix now leaf pool).map List.length).sum +
    ((leaf :: pool).map fun c => (rootRow roots c).length).sum

theorem sum_map_const {α : Type} (l : List α) (f : α → Nat) (k : Nat) (h : ∀ a, f a = k) :
    (l.map f).sum = l.length * k := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih, h, Nat.succ_mul, Nat.add_comm]

theorem sigChecks_eq (roots pool : List Cert) (now : Int) (leaf : Cert) :
    sigChecks roots pool now leaf = (pool.length + 1) * (pool.length + roots.length) := by
  unfold sigChecks edgeMatrix
  rw [List.map_map, sum_map_const _ _ pool.length (by simp),
    sum_map_const _ _ roots.length (by simp [rootRow])]
  simp [Nat.mul_add]

/-- **DoS bound**: whatever the server sends, path building does at most
    `9 · (8 + roots.length)` signature checks (one ECDSA/RSA verification each). -/
theorem validate_sigChecks (roots : List Cert) (chain : List ByteArray) (now : Int) (leaf : Cert) :
    sigChecks roots (poolOf chain) now leaf ≤ (maxPool + 1) * (maxPool + roots.length) := by
  rw [sigChecks_eq]
  have := poolOf_length chain
  exact Nat.mul_le_mul (by omega) (by omega)

end LeanTLS.X509
