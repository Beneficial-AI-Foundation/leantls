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
  key with matching names (`Der.NameMatch`, RFC 5280 §7.1 as a strict subset), every `iⱼ` is a CA (`cA=TRUE`, `keyCertSign` if `keyUsage` is present)
  in its validity period without unknown critical extensions, with serverAuth or
  anyExtendedKeyUsage if it has extendedKeyUsage, whose name constraints the leaf's names
  satisfy (`CaValid`, `NcOk`), as do the names of every certificate below it, and with `pathLenConstraint ≥ j - 1` (the number of
  intermediates below it), and the top certificate is a trusted root or is signed by a trusted
  root that is itself `CaValid`.
* `validate_cas`: the same for every CA of the path, stated on its own.
* `validate_sound`: `validate roots chain host now = .ok leaf → ValidPath roots now host chain leaf`.
* `pathLen_at`: in such a path the CA at position `k` (k intermediates below it) has
  `pathLen ≥ k` if it has one.
* `validate_sigChecks`: path building does at most `9 · (8 + roots.length)` signature checks,
  whatever the server sends; `dfs` checks no signatures (only Booleans, pathLen values and name
  constraints) and recurses on a fuel of at most 9.
* `validate_nc`: every CA's name constraints hold for every certificate below it in the path
  (RFC 5280 §6.1.3 (b),(c)), and the signing trust anchor's for the whole path.

These theorems say *which* signatures were checked (`signedBy`); what `signedBy` accepts is
proved in `LeanTLS.Spec.SigSound` (`signedBy_sound`: RSASSA-PSS, RSASSA-PKCS1-v1_5 or ECDSA
on P-256/P-384/P-521 against their specifications).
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

/-! ### name constraints -/

/-- RFC 5280 §4.2.1.10 for dNSName, on labels: the empty base covers every name; a base
    `.d` (first label empty) covers the names with at least one label in front of `d`; any other
    base `d` covers `d` itself and the names with labels in front of it. -/
def DnsWithin (b n : List String) : Prop :=
  b = [""] ∨ (∃ r, r ≠ [] ∧ b = "" :: r ∧ ∃ pre, pre ≠ [] ∧ n = pre ++ r) ∨
    (b.head? ≠ some "" ∧ ∃ pre, n = pre ++ b)

/-- A wildcard name `*.rest` could stand for a name under the base `b`. -/
def WildReaches (b n : List String) : Prop := ∃ rest, n = "*" :: rest ∧ ∃ pre, b = pre ++ rest

/-- iPAddress: `base` is address ‖ mask for addresses of `ip`'s length, and `ip` agrees with
    the address on every bit of the mask. -/
def IpWithin (base ip : ByteArray) : Prop :=
  base.size = 2 * ip.size ∧ ∀ k < ip.size,
    (Der.octets ip).getD k 0 &&& (Der.octets base).getD (ip.size + k) 0 =
      (Der.octets base).getD k 0 &&& (Der.octets base).getD (ip.size + k) 0

/-- **The leaf's names satisfy `ca`'s name constraints.** Every dNSName / iPAddress entry of
    the leaf lies in some permitted subtree of its form (when `ca` has any) and in no excluded
    subtree; a wildcard dNSName also must not be able to stand for an excluded name. -/
structure NcOk (ca leaf : Cert) : Prop where
  dnsPermitted : ∀ n ∈ leaf.dnsNames, ca.ncPermDns ≠ [] →
    ∃ b ∈ ca.ncPermDns, DnsWithin (labels b) (labels n)
  dnsExcluded : ∀ n ∈ leaf.dnsNames, ∀ b ∈ ca.ncExclDns,
    ¬ DnsWithin (labels b) (labels n) ∧ ¬ WildReaches (labels b) (labels n)
  ipPermitted : ∀ a ∈ leaf.ipAddrs, ca.ncPermIp ≠ [] → ∃ b ∈ ca.ncPermIp, IpWithin b a
  ipExcluded : ∀ a ∈ leaf.ipAddrs, ∀ b ∈ ca.ncExclIp, ¬ IpWithin b a

theorem dnsWithin_iff (b n : List String) : dnsWithin b n = true ↔ DnsWithin b n := by
  unfold dnsWithin DnsWithin
  split
  · simp
  · rename_i rest hne
    have hr : rest ≠ [] := by rintro rfl; exact hne rfl
    simp only [Bool.and_eq_true, List.isSuffixOf_iff_suffix, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨pre, rfl⟩, hl⟩
      refine .inr (.inl ⟨rest, hr, rfl, pre, ?_, rfl⟩)
      rintro rfl; simp at hl
    · rintro (h | ⟨r, -, he, pre, hp, rfl⟩ | ⟨h, -⟩)
      · exact absurd (by simpa using h) hne
      · simp only [List.cons.injEq, true_and] at he; subst he
        refine ⟨⟨pre, rfl⟩, ?_⟩
        cases pre with
        | nil => exact absurd rfl hp
        | cons _ _ => simp; omega
      · simp at h
  · rename_i h1 h2
    simp only [List.isSuffixOf_iff_suffix]
    have hh : b.head? ≠ some "" := by
      intro h
      cases b with
      | nil => simp at h
      | cons x xs =>
        simp only [List.head?_cons, Option.some.injEq] at h; subst h
        exact h2 xs rfl
    constructor
    · rintro ⟨pre, rfl⟩; exact .inr (.inr ⟨hh, pre, rfl⟩)
    · rintro (rfl | ⟨r, _, rfl, _⟩ | ⟨_, pre, rfl⟩)
      · exact (h1 rfl).elim
      · exact (h2 r rfl).elim
      · exact ⟨pre, rfl⟩

theorem wildReaches_iff (b n : List String) : wildReaches b n = true ↔ WildReaches b n := by
  unfold wildReaches WildReaches
  split
  · rename_i rest
    simp only [List.isSuffixOf_iff_suffix, List.cons.injEq, true_and, exists_eq_left']
    exact ⟨fun ⟨pre, h⟩ => ⟨pre, h.symm⟩, fun ⟨pre, h⟩ => ⟨pre, h.symm⟩⟩
  · rename_i h
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro rest hn; exact fun _ _ => h rest hn

theorem ipWithin_iff (b a : ByteArray) : ipWithin b a = true ↔ IpWithin b a := by
  simp [ipWithin, IpWithin, List.all_eq_true, List.mem_range]

theorem ncOk_sound (ca leaf : Cert) (h : ncOk ca leaf = true) : NcOk ca leaf := by
  simp only [ncOk, dnsNameOk, ipNameOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
    List.isEmpty_iff, decide_eq_true_eq, Bool.not_eq_true', List.any_eq_false,
    List.any_eq_true] at h
  obtain ⟨hd, hi⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn hne
    rcases (hd n hn).1 with h | ⟨b, hb, hw⟩
    · exact absurd h hne
    · exact ⟨b, hb, (dnsWithin_iff _ _).1 hw⟩
  · intro n hn b hb
    have := (hd n hn).2 b hb
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at this
    exact ⟨fun h => by rw [(dnsWithin_iff _ _).2 h] at this; simp at this,
      fun h => by rw [(wildReaches_iff _ _).2 h] at this; simp at this⟩
  · intro a ha hne
    rcases (hi a ha).1 with h | ⟨b, hb, hw⟩
    · exact absurd h hne
    · exact ⟨b, hb, (ipWithin_iff _ _).1 hw⟩
  · intro a ha b hb hw
    have := (hi a ha).2 b hb
    rw [(ipWithin_iff _ _).2 hw] at this; simp at this

/-! ### issuers and anchors -/

/-- What every certificate that signs another one in the path must satisfy (intermediates and
    a trust anchor that is not the top certificate itself): a CA (`cA=TRUE`, `keyCertSign` if it
    has `keyUsage`), inside its validity period, no unknown critical extension, `serverAuth` or
    `anyExtendedKeyUsage` if it has `extendedKeyUsage`, and the leaf satisfies its name
    constraints. -/
structure CaValid (now : Int) (leaf ca : Cert) : Prop where
  isCA : ca.isCA = true
  keyCertSign : ∀ ku, ca.keyUsage = some ku → ku &&& KU_KEY_CERT_SIGN ≠ 0
  notBefore : ca.notBefore ≤ now
  notAfter : now ≤ ca.notAfter
  noUnknownCritical : ca.unknownCritical = []
  serverAuth : ca.ekuServerAuth ≠ some false
  nameConstraints : NcOk ca leaf

/-- `c`, the top of the path `path` (`c` and every certificate below it), is a trusted root
    itself, or a trusted root that is a valid CA (`CaValid`), whose subject name matches `c`'s
    issuer name (`Der.NameMatch`) and whose name constraints every certificate of the path
    satisfies, signed it. -/
def Anchored (roots : List Cert) (now : Int) (leaf c : Cert) (path : List Cert) : Prop :=
  ∃ r ∈ roots, r.der = c.der ∨ (Der.NameMatch r.subjectName c.issuerName ∧
    signedBy c r.key = true ∧ CaValid now leaf r ∧ ∀ x ∈ path, NcOk r x)

/-- `ca` legitimately issued `child` in a path for `leaf`, where `depth` intermediates lie below
    `ca` in the path. -/
structure IssuerValid (now : Int) (leaf child ca : Cert) (depth : Nat) : Prop where
  name : Der.NameMatch ca.subjectName child.issuerName
  signature : signedBy child ca.key = true
  valid : CaValid now leaf ca
  pathLen : ∀ pl, ca.pathLen = some pl → depth ≤ pl

/-- `PathUp roots now leaf below c d [i₁, …, iₖ]`: `i₁` issued `c` (with `d` intermediates below
    `i₁`) and `c` and every certificate in `below` (those under `c` in the path) satisfy `i₁`'s
    name constraints (RFC 5280 §6.1.3 (b),(c)), `i₂` issued `i₁` likewise, …, and the top
    certificate is `Anchored` for the whole path. -/
def PathUp (roots : List Cert) (now : Int) (leaf : Cert) :
    List Cert → Cert → Nat → List Cert → Prop
  | below, c, _, [] => Anchored roots now leaf c (c :: below)
  | below, c, d, i :: is => IssuerValid now leaf c i d ∧ (∀ x ∈ c :: below, NcOk i x) ∧
      PathUp roots now leaf (c :: below) i (d + 1) is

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
      (∀ x ∈ ints, ∃ d ∈ chain.drop 1, parse d = .ok x) ∧ PathUp roots now leaf [] leaf 0 ints

/-- **pathLenConstraint, RFC 5280 §4.2.1.9**: the CA at position `k` of a path (with `d + k`
    intermediates below it) has `pathLen ≥ d + k` if it has one. -/
theorem pathLen_at (roots : List Cert) (now : Int) (leaf : Cert) :
    ∀ (ints below : List Cert) (c : Cert) (d : Nat), PathUp roots now leaf below c d ints →
      ∀ (k : Nat) (hk : k < ints.length) (pl : Nat), ints[k].pathLen = some pl → d + k ≤ pl := by
  intro ints
  induction ints with
  | nil => intro _ _ _ _ k hk; simp at hk
  | cons i is ih =>
    intro below c d h k hk pl hpl
    cases k with
    | zero => simpa using h.1.pathLen pl hpl
    | succ k =>
      have := ih (c :: below) i (d + 1) h.2.2 k (by simpa using hk) pl hpl
      omega

/-- **Name constraints apply to every certificate below a CA** (RFC 5280 §6.1.3 (b),(c)): in a
    path, the CA at position `k` has the certificates below it (`(ints.take k).reverse`, then
    `c` and `below`) inside its name constraints. -/
theorem pathUp_nc (roots : List Cert) (now : Int) (leaf : Cert) :
    ∀ (ints below : List Cert) (c : Cert) (d : Nat), PathUp roots now leaf below c d ints →
      ∀ (k : Nat) (hk : k < ints.length), ∀ x ∈ (ints.take k).reverse ++ c :: below,
        NcOk ints[k] x := by
  intro ints
  induction ints with
  | nil => intro _ _ _ _ k hk; simp at hk
  | cons i is ih =>
    intro below c d h k hk x hx
    cases k with
    | zero => simpa using h.2.1 x (by simpa using hx)
    | succ k =>
      refine ih (c :: below) i (d + 1) h.2.2 k (by simpa using hk) x ?_
      simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using hx

theorem caValid_of (now : Int) (leaf i : Cert) (h1 : issuerOk now i = true)
    (h2 : ncOk i leaf = true) : CaValid now leaf i := by
  simp only [issuerOk, timeOk, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at h1
  obtain ⟨⟨⟨⟨⟨hb, ha⟩, hu⟩, hc⟩, hk⟩, he⟩ := h1
  refine ⟨hc, ?_, hb, ha, hu, ?_, ncOk_sound i leaf h2⟩
  · intro ku hku; rw [hku] at hk; simpa using hk
  · intro hf; rw [hf] at he; simp at he

theorem issues_sound' (now : Int) (leaf i c : Cert) (h : issues now leaf i c = true) :
    Der.NameMatch i.subjectName c.issuerName ∧ signedBy c i.key = true ∧ CaValid now leaf i := by
  simp only [issues, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact ⟨(Der.nameMatch_iff _ _).1 h1, h4, caValid_of now leaf i h2 h3⟩

theorem issues_sound (now : Int) (leaf i c : Cert) (d : Nat) (h : issues now leaf i c = true)
    (hp : pathLenOk i.pathLen d = true) : IssuerValid now leaf c i d := by
  obtain ⟨h1, h2, h3⟩ := issues_sound' now leaf i c h
  refine ⟨h1, h2, h3, ?_⟩
  intro pl hpl; rw [pathLenOk, hpl] at hp; simpa using hp

theorem all_ncOk {i : Cert} {path : List Cert} (h : path.all (ncOk i ·) = true) :
    ∀ x ∈ path, NcOk i x := by
  simp only [List.all_eq_true] at h
  exact fun x hx => ncOk_sound i x (h x hx)

section search
variable (roots pool : List Cert) (now : Int) (leaf : Cert)

/-- The search's bookkeeping vectors (see `chainOk`). -/
abbrev topV : List Bool := (leaf :: pool).map fun c => roots.any (fun r => r.der == c.der)
abbrev rootV : List (List Bool) := (leaf :: pool).map (rootRow now leaf roots)

/-- **Soundness of the depth-first search.** At a node `c` holding `cert` with the certificates
    `below` under it, if every valid continuation above `cert` extends to a full path from the
    leaf, an accepting search yields a full path. -/
theorem dfs_sound (fuel : Nat) : ∀ (c : Nat) (onPath : List Nat) (cert : Cert) (below : List Cert),
    (leaf :: pool)[c]? = some cert →
    (∀ tail : List Cert, (∀ x ∈ tail, x ∈ pool) → PathUp roots now leaf below cert below.length tail →
      ∃ full : List Cert, full.length = below.length + tail.length ∧ (∀ x ∈ full, x ∈ pool) ∧
        PathUp roots now leaf [] leaf 0 full) →
    below.length + fuel ≤ pool.length + 1 →
    dfs roots pool (edgeMatrix now leaf pool) (topV roots pool leaf) (rootV roots pool now leaf)
      fuel c onPath (cert :: below) = true →
    ∃ full : List Cert, full.length ≤ pool.length ∧ (∀ x ∈ full, x ∈ pool) ∧
      PathUp roots now leaf [] leaf 0 full := by
  induction fuel with
  | zero => intro _ _ _ _ _ _ _ h; simp [dfs] at h
  | succ fuel ih =>
    intro c onPath cert below hcert K hd h
    simp only [dfs, Bool.or_eq_true, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
    rcases h with (ha | ⟨k, hk, he, hn⟩) | ⟨j, hj, ⟨⟨⟨_, hpl⟩, he⟩, hn⟩, hrec⟩
    · simp only [topV, List.getD_eq_getElem?_getD, List.getElem?_map, hcert, Option.map_some,
        Option.getD_some, List.any_eq_true, beq_iff_eq] at ha
      obtain ⟨r, hr, he⟩ := ha
      obtain ⟨full, hl, hm, hp⟩ := K [] (by simp) ⟨r, hr, .inl he⟩
      exact ⟨full, by simp at hl; omega, hm, hp⟩
    · simp only [rootV, rootRow, List.getD_eq_getElem?_getD, List.getElem?_map, hcert,
        Option.map_some, Option.getD_some, List.getElem?_eq_getElem hk] at he
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hn
      obtain ⟨h1, h2, h3⟩ := issues_sound' now leaf roots[k] cert he
      obtain ⟨full, hl, hm, hp⟩ :=
        K [] (by simp) ⟨roots[k], List.getElem_mem hk, .inr ⟨h1, h2, h3, all_ncOk hn⟩⟩
      exact ⟨full, by simp at hl; omega, hm, hp⟩
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at hpl hn hrec
      simp only [List.length_cons, Nat.add_sub_cancel] at hpl
      have he' : issues now leaf pool[j] cert = true := by
        simpa only [edgeMatrix, List.getD_eq_getElem?_getD, List.getElem?_map, hcert,
          Option.map_some, Option.getD_some, List.getElem?_eq_getElem hj] using he
      have hiv := issues_sound now leaf pool[j] cert below.length he' hpl
      refine ih (j + 1) _ pool[j] (cert :: below) (by simp [List.getElem?_eq_getElem hj]) ?_
        (by simp; omega) hrec
      intro tail htail hpath
      obtain ⟨full, hl, hm, hp⟩ := K (pool[j] :: tail)
        (by intro x hx; simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact List.getElem_mem hj
            · exact htail x hx)
        ⟨hiv, all_ncOk hn, by simpa using hpath⟩
      exact ⟨full, by simp at hl ⊢; omega, hm, hp⟩

theorem chainOk_sound (h : chainOk roots pool now leaf = true) :
    ∃ full : List Cert, full.length ≤ pool.length ∧ (∀ x ∈ full, x ∈ pool) ∧
      PathUp roots now leaf [] leaf 0 full :=
  dfs_sound roots pool now leaf _ 0 [0] leaf [] rfl
    (fun tail _ hp => ⟨tail, by simp, by assumption, hp⟩) (by simp) h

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
    ∃ ints : List Cert, PathUp roots now leaf [] leaf 0 ints ∧
      ∀ (k : Nat) (hk : k < ints.length) (pl : Nat), ints[k].pathLen = some pl → k ≤ pl := by
  obtain ⟨_, _, _, _, ints, _, _, hp⟩ := validate_sound roots chain host now leaf h
  exact ⟨ints, hp, fun k hk pl hpl => by
    simpa using pathLen_at roots now leaf ints [] leaf 0 hp k hk pl hpl⟩

/-- Every certificate above the start of a path is a valid CA for the leaf. -/
theorem pathUp_cas (roots : List Cert) (now : Int) (leaf : Cert) :
    ∀ (ints below : List Cert) (c : Cert) (d : Nat), PathUp roots now leaf below c d ints →
      (∀ i ∈ ints, CaValid now leaf i) ∧
        Anchored roots now leaf (ints.getLast?.getD c) (ints.reverse ++ c :: below) := by
  intro ints
  induction ints with
  | nil => intro below c d h; exact ⟨by simp, by simpa [PathUp] using h⟩
  | cons i is ih =>
    intro below c d h
    obtain ⟨h1, h2⟩ := ih (c :: below) i (d + 1) h.2.2
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact h.1.valid
      · exact h1 x hx
    · have e : (i :: is).reverse ++ c :: below = is.reverse ++ i :: c :: below := by simp
      rw [e]
      cases is with
      | nil => simpa using h2
      | cons j js => simpa [List.getLast?_cons] using h2

/-- **Name constraints, trust anchors and intermediates in accepted chains.** If `validate`
    accepts, there is a path `leaf ← i₁ ← … ← iₖ` from the certificates the server sent such that
    every `iⱼ` is a CA in its validity period, with `keyCertSign` (if it has keyUsage),
    `serverAuth` or `anyExtendedKeyUsage` (if it has extendedKeyUsage), and the leaf's names
    satisfy its name constraints (`NcOk`); and the top certificate either is a trusted root or
    was signed by a trusted root that satisfies all of the same (`CaValid`). -/
theorem validate_cas (roots : List Cert) (chain : List ByteArray) (host : String) (now : Int)
    (leaf : Cert) (h : validate roots chain host now = .ok leaf) :
    ∃ ints : List Cert, (∀ i ∈ ints, CaValid now leaf i) ∧
      ∃ r ∈ roots, r.der = (ints.getLast?.getD leaf).der ∨
        (Der.NameMatch r.subjectName (ints.getLast?.getD leaf).issuerName ∧
          signedBy (ints.getLast?.getD leaf) r.key = true ∧ CaValid now leaf r ∧
          ∀ x ∈ ints.reverse ++ [leaf], NcOk r x) := by
  obtain ⟨_, _, _, _, ints, _, _, hp⟩ := validate_sound roots chain host now leaf h
  exact ⟨ints, (pathUp_cas roots now leaf ints [] leaf 0 hp)⟩

/-- **Name constraints on intermediates' own names (RFC 5280 §6.1.3 (b),(c)).** If `validate`
    accepts, there is a path `leaf ← i₁ ← … ← iₖ` (each `iⱼ` issued the one below it with a
    matching name, `PathUp`) in which every certificate below `iⱼ` (the leaf and
    `i₁ … iⱼ₋₁`) satisfies `iⱼ`'s name constraints, and every certificate of the path satisfies
    those of the trust anchor that signed the top one (`Anchored`). -/
theorem validate_nc (roots : List Cert) (chain : List ByteArray) (host : String) (now : Int)
    (leaf : Cert) (h : validate roots chain host now = .ok leaf) :
    ∃ ints : List Cert, PathUp roots now leaf [] leaf 0 ints ∧
      ∀ (k : Nat) (hk : k < ints.length), ∀ x ∈ (ints.take k).reverse ++ [leaf],
        NcOk ints[k] x := by
  obtain ⟨_, _, _, _, ints, _, _, hp⟩ := validate_sound roots chain host now leaf h
  exact ⟨ints, hp, pathUp_nc roots now leaf ints [] leaf 0 hp⟩

/-- **pathLenOk is the RFC 5280 rule** (`depth ≤ pathLen`, not `depth ≤ pathLen + 1`). -/
theorem pathLenOk_iff (pl : Option Nat) (depth : Nat) :
    pathLenOk pl depth = true ↔ ∀ n, pl = some n → depth ≤ n := by
  cases pl <;> simp [pathLenOk]

/-! ## work bound -/

/-- The number of signature verifications path building can do: one per entry of
    `edgeMatrix` and one per entry of each `rootRow`. These are the only places `signedBy` is
    called during path building; `dfs` checks no signatures. -/
def sigChecks (roots pool : List Cert) (now : Int) (leaf : Cert) : Nat :=
  ((edgeMatrix now leaf pool).map List.length).sum +
    ((leaf :: pool).map fun c => (rootRow now leaf roots c).length).sum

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
