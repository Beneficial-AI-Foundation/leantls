/-!
# URLs: parsing, relative resolution, dot-segment removal (RFC 3986 §5.2)
-/
namespace LeanBrowse

structure Url where
  scheme : String      -- "https" or "http"
  host : String
  port : Nat
  path : String        -- path + optional "?query", always starts with "/"
  deriving DecidableEq, Repr, Inhabited

def Url.defaultPort : String → Nat
  | "http" => 80
  | _ => 443

def Url.toString (u : Url) : String :=
  let p := if u.port == Url.defaultPort u.scheme then "" else s!":{u.port}"
  s!"{u.scheme}://{u.host}{p}{u.path}"

instance : ToString Url := ⟨Url.toString⟩

/-! ## dot segments -/

/-- Remove `.` and `..` path segments. -/
def removeDots : List String → List String → List String
  | [], acc => acc.reverse
  | s :: rest, acc =>
    if s = "." then removeDots rest acc
    else if s = ".." then removeDots rest acc.tail
    else removeDots rest (s :: acc)

/-- The string-segment helper never outputs a `..` segment (given an accumulator without one).
A fact about this list function only: the browser's guarantee about the path it actually requests
is `requestTarget_no_dot_segments` below (the browser normalizes with `removeDotSegs`). -/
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

/-- The string-segment helper never outputs a `.` segment. -/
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

/-! ## Path normalization (what the browser requests)

Every request-target lbrowse sends is `normalizePath` of the URL's path:

1. `\` becomes `/` (WHATWG URL parsing does this for http(s));
2. every character that is not visible ASCII (space, controls, DEL, non-ASCII) is percent-encoded
   as UTF-8, so no CR, LF or space can reach the request line;
3. in the part before the first `?`, dot segments are removed (RFC 3986 §5.2.4). `.` and `..` are
   recognised in their percent-encoded spellings too (`%2e`, `.%2e`, `%2e.`, `%2e%2e`, any case),
   since servers decode those to the same thing.

The query (from the first `?`) is kept as is, after step 2. Proved below:
`normalizePath_segs` (no dot segment in the requested path) and `normalizePath_visible`. -/

def visibleAscii (c : Char) : Bool := 0x21 ≤ c.toNat && c.toNat ≤ 0x7E

def hexDigitChar (d : Nat) : Char := if d < 10 then Char.ofNat (48 + d) else Char.ofNat (55 + d)

/-- Upper-case hex digit of `n % 16`. -/
def hexUpper (n : Nat) : Char := hexDigitChar (n % 16)

theorem hexDigitChar_visible : ∀ d, d < 16 → visibleAscii (hexDigitChar d) = true := by decide

theorem hexUpper_visible (n : Nat) : visibleAscii (hexUpper n) = true :=
  hexDigitChar_visible _ (Nat.mod_lt _ (by decide))

/-- Percent-encode a character unless it is visible ASCII. -/
def pctEncodeChar (c : Char) : List Char :=
  if visibleAscii c then [c]
  else (String.singleton c).toUTF8.toList.flatMap fun b =>
    ['%', hexUpper (b.toNat / 16), hexUpper b.toNat]

theorem pctEncodeChar_visible (c : Char) : ∀ x ∈ pctEncodeChar c, visibleAscii x = true := by
  intro x hx
  unfold pctEncodeChar at hx
  split at hx
  · simp only [List.mem_singleton] at hx
    subst hx
    assumption
  · simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hx
    obtain ⟨b, -, hx⟩ := hx
    rcases hx with rfl | rfl | rfl
    · decide
    · exact hexUpper_visible _
    · exact hexUpper_visible _

def encodePathChars (p : List Char) : List Char :=
  (p.map fun c => if c = '\\' then '/' else c).flatMap pctEncodeChar

theorem encodePathChars_visible (p : List Char) : ∀ x ∈ encodePathChars p, visibleAscii x = true := by
  intro x hx
  simp only [encodePathChars, List.mem_flatMap] at hx
  obtain ⟨c, -, hx⟩ := hx
  exact pctEncodeChar_visible c x hx

/-! ### Splitting and joining at a separator -/

def consHead (s : List Char) : List (List Char) → List (List Char)
  | [] => [s]
  | t :: ts => (s ++ t) :: ts

/-- Split at every `sep` (`splitBy '/' "/a/b" = ["", "a", "b"]`). -/
def splitBy (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs => if c = sep then [] :: splitBy sep cs else consHead [c] (splitBy sep cs)

/-- Join with `sep` between the parts. -/
def joinBy (sep : Char) : List (List Char) → List Char
  | [] => []
  | [s] => s
  | s :: t :: ts => s ++ sep :: joinBy sep (t :: ts)

theorem splitBy_ne_nil (sep : Char) (l : List Char) : splitBy sep l ≠ [] := by
  cases l with
  | nil => simp [splitBy]
  | cons c cs =>
    simp only [splitBy]
    split
    · simp
    · cases splitBy sep cs <;> simp [consHead]

theorem splitBy_sep_cons (sep : Char) (l : List Char) : splitBy sep (sep :: l) = [] :: splitBy sep l := by
  simp [splitBy]

/-- Every part of `splitBy sep l` consists of characters of `l` other than `sep`. -/
theorem mem_splitBy (sep : Char) : ∀ (l : List Char), ∀ x ∈ splitBy sep l, ∀ c ∈ x, c ∈ l ∧ c ≠ sep
  | [] => by simp [splitBy]
  | d :: ds => by
    have ih := mem_splitBy sep ds
    intro x hx c hc
    simp only [splitBy] at hx
    split at hx
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · simp at hc
      · exact ⟨List.mem_cons_of_mem _ (ih x hx c hc).1, (ih x hx c hc).2⟩
    · rename_i hd
      cases hs : splitBy sep ds with
      | nil => exact absurd hs (splitBy_ne_nil sep ds)
      | cons t ts =>
        rw [hs] at hx
        simp only [consHead, List.mem_cons] at hx
        rcases hx with rfl | hx
        · simp only [List.singleton_append, List.mem_cons] at hc
          rcases hc with rfl | hc
          · exact ⟨by simp, hd⟩
          · have := ih t (by rw [hs]; simp) c hc
            exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩
        · have := ih x (by rw [hs]; simp [hx]) c hc
          exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

theorem consHead_consHead (a b : List Char) (x : List (List Char)) :
    consHead a (consHead b x) = consHead (a ++ b) x := by
  cases x <;> simp [consHead]

theorem splitBy_append (sep : Char) (l : List Char) : ∀ (s : List Char), sep ∉ s →
    splitBy sep (s ++ l) = consHead s (splitBy sep l)
  | [], _ => by
    cases h : splitBy sep l with
    | nil => exact absurd h (splitBy_ne_nil sep l)
    | cons t ts => simp [consHead, h]
  | c :: s, hs => by
    have hc : c ≠ sep := fun h => hs (h ▸ by simp)
    have hs' : sep ∉ s := fun h => hs (List.mem_cons_of_mem _ h)
    simp only [List.cons_append, splitBy, hc, ↓reduceIte]
    rw [splitBy_append sep l s hs', consHead_consHead]
    rfl

theorem splitBy_joinBy (sep : Char) : ∀ (ss : List (List Char)), ss ≠ [] → (∀ s ∈ ss, sep ∉ s) →
    splitBy sep (joinBy sep ss) = ss
  | [], h, _ => absurd rfl h
  | [s], _, hs => by
    have := splitBy_append sep [] s (hs s (by simp))
    simp only [List.append_nil] at this
    simp only [joinBy]
    rw [this]
    simp [splitBy, consHead]
  | s :: t :: ts, _, hs => by
    simp only [joinBy]
    rw [splitBy_append sep _ s (hs s (by simp)), splitBy_sep_cons,
      splitBy_joinBy sep (t :: ts) (by simp) (fun x hx => hs x (by simp [hx]))]
    simp [consHead]

theorem mem_joinBy (sep : Char) : ∀ (ss : List (List Char)) (c : Char),
    c ∈ joinBy sep ss → c = sep ∨ ∃ s ∈ ss, c ∈ s
  | [], c, h => by simp [joinBy] at h
  | [s], c, h => .inr ⟨s, by simp, by simpa [joinBy] using h⟩
  | s :: t :: ts, c, h => by
    simp only [joinBy, List.mem_append, List.mem_cons] at h
    rcases h with h | h | h
    · exact .inr ⟨s, by simp, h⟩
    · exact .inl h
    · rcases mem_joinBy sep (t :: ts) c h with h | ⟨x, hx, hc⟩
      · exact .inl h
      · exact .inr ⟨x, List.mem_cons_of_mem _ hx, hc⟩

theorem mem_takeWhile' (p : Char → Bool) : ∀ (l : List Char) (c : Char),
    c ∈ l.takeWhile p → c ∈ l ∧ p c = true
  | [], c, h => by simp at h
  | d :: ds, c, h => by
    cases hp : p d
    · simp [List.takeWhile, hp] at h
    · simp only [List.takeWhile, hp, List.mem_cons] at h
      rcases h with rfl | h
      · exact ⟨by simp, hp⟩
      · have := mem_takeWhile' p ds c h
        exact ⟨List.mem_cons_of_mem _ this.1, this.2⟩

theorem mem_dropWhile' (p : Char → Bool) : ∀ (l : List Char) (c : Char), c ∈ l.dropWhile p → c ∈ l
  | [], c, h => by simp at h
  | d :: ds, c, h => by
    cases hp : p d
    · simp only [List.dropWhile, hp] at h; exact h
    · simp only [List.dropWhile, hp] at h; exact List.mem_cons_of_mem _ (mem_dropWhile' p ds c h)

theorem takeWhile_dropWhile (p : Char → Bool) : ∀ l : List Char, (l.dropWhile p).takeWhile p = []
  | [] => rfl
  | c :: cs => by
    cases hp : p c
    · simp [List.dropWhile, hp]
    · simp only [List.dropWhile, hp]; exact takeWhile_dropWhile p cs

/-! ### Dot segments -/

/-- `.` or a percent-encoded spelling of it. -/
def isDotSeg (s : List Char) : Bool := s == ['.'] || s.map Char.toLower == ['%', '2', 'e']

/-- `..` or a percent-encoded spelling of it. -/
def isDotDotSeg (s : List Char) : Bool :=
  [['.', '.'], ['.', '%', '2', 'e'], ['%', '2', 'e', '.'], ['%', '2', 'e', '%', '2', 'e']].contains
    (s.map Char.toLower)

/-- A path segment that is neither a dot nor a dot-dot segment. -/
def CleanSeg (s : List Char) : Prop := isDotSeg s = false ∧ isDotDotSeg s = false

/-- RFC 3986 §5.2.4 on a segment list: drop `.`, and drop `..` together with the segment before it
(nothing above the root). -/
def removeDotSegs : List (List Char) → List (List Char) → List (List Char)
  | [], acc => acc.reverse
  | s :: rest, acc =>
    if isDotSeg s then removeDotSegs rest acc
    else if isDotDotSeg s then removeDotSegs rest acc.tail
    else removeDotSegs rest (s :: acc)

theorem removeDotSegs_clean : ∀ (segs acc : List (List Char)), (∀ x ∈ acc, CleanSeg x) →
    ∀ x ∈ removeDotSegs segs acc, CleanSeg x
  | [], acc, h => by
    intro x hx
    simp only [removeDotSegs, List.mem_reverse] at hx
    exact h x hx
  | s :: rest, acc, h => by
    intro x hx
    simp only [removeDotSegs] at hx
    split at hx
    · exact removeDotSegs_clean rest acc h x hx
    · split at hx
      · exact removeDotSegs_clean rest acc.tail (fun y hy => h y (List.mem_of_mem_tail hy)) x hx
      · rename_i h1 h2
        refine removeDotSegs_clean rest (s :: acc) ?_ x hx
        intro y hy
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact ⟨by simpa using h1, by simpa using h2⟩
        · exact h y hy

theorem removeDotSegs_sub : ∀ (segs acc : List (List Char)), ∀ x ∈ removeDotSegs segs acc,
    x ∈ segs ∨ x ∈ acc
  | [], acc => by
    intro x hx
    simp only [removeDotSegs, List.mem_reverse] at hx
    exact .inr hx
  | s :: rest, acc => by
    intro x hx
    simp only [removeDotSegs] at hx
    split at hx
    · rcases removeDotSegs_sub rest acc x hx with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h
    · split at hx
      · rcases removeDotSegs_sub rest acc.tail x hx with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr (List.mem_of_mem_tail h)
      · rcases removeDotSegs_sub rest (s :: acc) x hx with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact .inl (by simp)
          · exact .inr h

def dropLeadingEmpty : List (List Char) → List (List Char)
  | [] => []
  | [] :: rest => rest
  | (c :: s) :: rest => (c :: s) :: rest

theorem mem_dropLeadingEmpty {x : List Char} : ∀ {l : List (List Char)}, x ∈ dropLeadingEmpty l → x ∈ l
  | [], h => h
  | [] :: _, h => List.mem_cons_of_mem _ h
  | (_ :: _) :: _, h => h

/-- The segments of a normalized path (the part before `?`). A trailing `.`/`..` leaves a trailing
`/` (an empty last segment), as in RFC 3986. -/
def normSegs (path : List Char) : List (List Char) :=
  let segs := dropLeadingEmpty (splitBy '/' path)
  let out := removeDotSegs segs []
  match segs.getLast? with
  | some s => if isDotSeg s || isDotDotSeg s then out ++ [[]] else out
  | none => out

theorem normSegs_clean (path : List Char) : ∀ x ∈ normSegs path, CleanSeg x := by
  intro x hx
  have hout : ∀ y ∈ removeDotSegs (dropLeadingEmpty (splitBy '/' path)) [], CleanSeg y :=
    removeDotSegs_clean _ [] (by simp)
  have hnil : CleanSeg [] := ⟨by decide, by decide⟩
  unfold normSegs at hx
  dsimp only at hx
  split at hx
  · split at hx
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hout x hx
      · exact hnil
    · exact hout x hx
  · exact hout x hx

theorem normSegs_sub (path : List Char) : ∀ x ∈ normSegs path, ∀ c ∈ x, c ∈ path ∧ c ≠ '/' := by
  intro x hx c hc
  have hout : ∀ y ∈ removeDotSegs (dropLeadingEmpty (splitBy '/' path)) [], ∀ c ∈ y, c ∈ path ∧ c ≠ '/' := by
    intro y hy c hc
    rcases removeDotSegs_sub _ [] y hy with h | h
    · exact mem_splitBy '/' path y (mem_dropLeadingEmpty h) c hc
    · simp at h
  unfold normSegs at hx
  dsimp only at hx
  split at hx
  · split at hx
    · simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact hout x hx c hc
      · simp at hc
    · exact hout x hx c hc
  · exact hout x hx c hc

/-- Normalize a path (with optional `?query`) as characters. -/
def normalizePathChars (p : List Char) : List Char :=
  let e := encodePathChars p
  '/' :: (joinBy '/' (normSegs (e.takeWhile (· != '?'))) ++ e.dropWhile (· != '?'))

/-- Normalize an absolute path; the result is what lbrowse puts in the request line. -/
def normalizePath (p : String) : String := String.ofList (normalizePathChars p.toList)

/-- The segments of the path a request-target names: split at `/`, up to the first `?`. -/
def requestPathSegs (target : String) : List (List Char) :=
  splitBy '/' (target.toList.takeWhile (· != '?'))

theorem takeWhile_slash_join (J e : List Char) (hJ : ∀ c ∈ J, (c != '?') = true) :
    ('/' :: (J ++ e.dropWhile (· != '?'))).takeWhile (· != '?') = '/' :: J := by
  have h1 : ('/' != '?') = true := by decide
  simp only [List.takeWhile, h1]
  rw [List.takeWhile_append_of_pos hJ, takeWhile_dropWhile, List.append_nil]

/-- **No dot segment in a normalized path**: the path part (before `?`) of `normalizePath p`, split
at `/`, contains no `.`, `..` or percent-encoded spelling of them, for every input `p`. -/
theorem normalizePath_segs (p : String) : ∀ seg ∈ requestPathSegs (normalizePath p), CleanSeg seg := by
  intro seg hseg
  simp only [requestPathSegs, normalizePath, String.toList_ofList, normalizePathChars] at hseg
  have hN := normSegs_sub ((encodePathChars p.toList).takeWhile (· != '?'))
  have hJ : ∀ c ∈ joinBy '/' (normSegs ((encodePathChars p.toList).takeWhile (· != '?'))),
      (c != '?') = true := by
    intro c hc
    rcases mem_joinBy '/' _ c hc with rfl | ⟨x, hx, hcx⟩
    · decide
    · exact (mem_takeWhile' _ _ c (hN x hx c hcx).1).2
  rw [takeWhile_slash_join _ _ hJ, splitBy_sep_cons] at hseg
  have hnil : CleanSeg [] := ⟨by decide, by decide⟩
  simp only [List.mem_cons] at hseg
  rcases hseg with rfl | hseg
  · exact hnil
  · generalize hS : normSegs ((encodePathChars p.toList).takeWhile (· != '?')) = S at hseg hN
    cases S with
    | nil => simp [joinBy, splitBy] at hseg; subst hseg; exact hnil
    | cons s ss =>
      rw [splitBy_joinBy '/' (s :: ss) (by simp) (fun x hx hm => (hN x hx '/' hm).2 rfl)] at hseg
      exact normSegs_clean _ seg (hS ▸ hseg)

/-- **A normalized path is visible ASCII**: no space, CR, LF, other control, DEL or non-ASCII. -/
theorem normalizePath_visible (p : String) : ∀ c ∈ (normalizePath p).toList, visibleAscii c = true := by
  intro c hc
  simp only [normalizePath, String.toList_ofList, normalizePathChars, List.mem_cons,
    List.mem_append] at hc
  have he := encodePathChars_visible p.toList
  rcases hc with rfl | hc | hc
  · decide
  · rcases mem_joinBy '/' _ c hc with rfl | ⟨x, hx, hcx⟩
    · decide
    · exact he c (mem_takeWhile' _ _ c (normSegs_sub _ x hx c hcx).1).1
  · exact he c (mem_dropWhile' _ _ c hc)

/-! ### Hosts -/

/-- Characters allowed in a host name: ASCII letters and digits, `-`, `.`, `_`. -/
def hostChar (c : Char) : Bool := c.isAlphanum || c == '-' || c == '.' || c == '_'

/-- The host as sent in `Host:` and used for DNS/SNI: only `hostChar`s survive. `parseUrl`
rejects any other host, so for a parsed URL this is the identity. -/
def cleanHost (h : String) : String := String.ofList (h.toList.filter hostChar)

theorem cleanHost_chars (h : String) : ∀ c ∈ (cleanHost h).toList, hostChar c = true := by
  intro c hc
  simp only [cleanHost, String.toList_ofList, List.mem_filter] at hc
  exact hc.2

/-- The request-target lbrowse sends for `u`. -/
def requestTarget (u : Url) : String := normalizePath u.path

/-- **The path lbrowse requests never names a dot segment** (`.`, `..`, `%2e`, `.%2e`, `%2e.`,
`%2e%2e`, any case), for every URL, however it was obtained (typed, linked or redirected to).
The query is not a path and is not inspected: `/p?x=/../etc` requests path `/p`. -/
theorem requestTarget_no_dot_segments (u : Url) :
    ∀ seg ∈ requestPathSegs (requestTarget u), isDotSeg seg = false ∧ isDotDotSeg seg = false :=
  normalizePath_segs u.path

/-- **No dot segment, in any spelling**, listed explicitly (not through `isDotSeg`/`isDotDotSeg`):
no segment of the request path is `.`, or (case-insensitively) `%2e`, `..`, `.%2e`, `%2e.` or
`%2e%2e`. -/
theorem requestTarget_no_dot_spellings (u : Url) :
    ∀ seg ∈ requestPathSegs (requestTarget u), seg ≠ ['.'] ∧
      seg.map Char.toLower ∉ [['%', '2', 'e'], ['.', '.'], ['.', '%', '2', 'e'], ['%', '2', 'e', '.'],
        ['%', '2', 'e', '%', '2', 'e']] := by
  intro seg hseg
  have h := requestTarget_no_dot_segments u seg hseg
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun he => by simp [he, isDotSeg] at h1, fun hm => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with h | h | h | h | h <;> simp_all [isDotSeg, isDotDotSeg]

theorem requestTarget_no_dotdot (u : Url) : ['.', '.'] ∉ requestPathSegs (requestTarget u) :=
  fun h => absurd (requestTarget_no_dot_segments u _ h).2 (by decide)

/-- **No CR, LF or space in the request-target**, so a URL cannot add header lines or break the
request line. -/
theorem requestTarget_no_crlf (u : Url) :
    ∀ c ∈ (requestTarget u).toList, c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ ' ' := by
  intro c hc
  have h := normalizePath_visible u.path c hc
  refine ⟨?_, ?_, ?_⟩ <;> (rintro rfl; revert h; decide)

/-- **No CR, LF, space or `:` in the `Host:` value lbrowse sends.** -/
theorem cleanHost_no_crlf (h : String) :
    ∀ c ∈ (cleanHost h).toList, c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ ' ' ∧ c ≠ ':' := by
  intro c hc
  have h := cleanHost_chars h c hc
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (rintro rfl; revert h; decide)

/-! ## parsing -/

def lower (s : String) : String := s.map Char.toLower

def dropPrefixCI (s pre : String) : Option String :=
  if lower (s.take pre.length).toString == pre then some (s.drop pre.length).toString else none

/-- The text before any `/`, `?` or `#` is `host:port` with a port of digits, as in `localhost:8443`. -/
def isHostPort (s : String) : Bool :=
  match ((((((s.splitOn "#").headD "").splitOn "/").headD "").splitOn "?").headD "").splitOn ":" with
  | [h, p] => !h.isEmpty && !p.isEmpty && p.all Char.isDigit
  | _ => false

/-- Parse an absolute `http(s)://` URL. A bare `host/path` or `host:port/path` (a port of digits) is
treated as https. Other text with a `:` and no `.` (`javascript:alert(1)`, `mailto:a@b`, `about:blank`)
is refused; `word:digits` (`tel:911`) reads as a host and a port. -/
def parseUrl (s : String) : Option Url := do
  let s := s.trimAscii.toString
  let (scheme, rest) ←
    match dropPrefixCI s "https://", dropPrefixCI s "http://" with
    | some r, _ => some ("https", r)
    | _, some r => some ("http", r)
    | none, none => if s.contains ':' && !(s.contains '.') && !isHostPort s then none else some ("https", s)
  let rest := (rest.splitOn "#").headD ""
  let authEnd := rest.toList.findIdx (fun c => c == '/' || c == '?')
  let auth := (rest.take authEnd).toString
  let path := (rest.drop authEnd).toString
  let path := if path.isEmpty then "/" else if path.startsWith "?" then "/" ++ path else path
  let auth := ((auth.splitOn "@").getLast?).getD auth   -- drop userinfo
  let (host, port) ← match auth.splitOn ":" with
    | [h] => some (h, Url.defaultPort scheme)
    | [h, p] => (fun n => (h, n)) <$> (if p.isEmpty then some (Url.defaultPort scheme) else p.toNat?)
    | _ => none
  let host := lower host
  -- only plain DNS names / IPv4 literals; a valid TCP port
  if host.isEmpty || !(host.all hostChar) || port == 0 || port > 65535 then none
  some { scheme, host, port, path := normalizePath path }

/-- Resolve `href` against `base` (absolute, scheme-relative, absolute-path, relative, query). -/
def resolve (base : Url) (href : String) : Option Url :=
  let h := href.trimAscii.toString
  if h.isEmpty then some base
  else if (dropPrefixCI h "http://").isSome || (dropPrefixCI h "https://").isSome then parseUrl h
  else if h.startsWith "//" then parseUrl (base.scheme ++ ":" ++ h)
  else if h.startsWith "#" then some base
  else
    let firstSeg := (h.splitOn "/").headD ""
    if firstSeg.contains ':' then none     -- mailto:, javascript:, tel:, …
    else
    let h := (h.splitOn "#").headD ""
    let basePath := (base.path.splitOn "?").headD "/"
    let p :=
      if h.startsWith "/" then h
      else if h.startsWith "?" then basePath ++ h
      else
        let dir := match (basePath.splitOn "/").dropLast with
          | [] => "/"
          | ds => "/".intercalate ds ++ "/"
        dir ++ h
    some { base with path := normalizePath p }

end LeanBrowse
