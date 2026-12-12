/-!
# Terminal-safe output

Everything lbrowse prints goes through this module. Page text, titles, link targets, URLs, status
lines and error messages are attacker-chosen, so a raw ESC/CSI/OSC sequence in them could move the
cursor, rewrite the "🔒 certificate verified" line or set the window title.

* `sanitize` replaces every C0 control (U+0000–U+001F, including CR and LF), DEL (U+007F), C1
  control (U+0080–U+009F) and invisible format character (`isFormat`: bidi embeddings, overrides,
  isolates and marks, zero-width characters, line/paragraph separators, tag characters) by a
  visible stand-in; only TAB is kept. A bidi override in a link could otherwise make the terminal
  show one host while lbrowse follows another.
* A `Doc` is a list of styled segments whose text is `SafeText` (a string together with the proof
  that it has no such control). Line breaks are the constant segment `nl`; the only escape
  sequences in the coloured output are the five fixed SGR codes of `Style.sgr`.

Proved: `sanitize_ok`, `Doc.plain_ok` (the plain output, printed when stdout is not a terminal or
`NO_COLOR` is set, has no control character except `\n` and `\t`) and `Doc.ansi_ok`.
-/
namespace LeanBrowse.Term

/-- Invisible format characters that change how a terminal lays out or joins text: ARABIC LETTER
MARK U+061C, MONGOLIAN VOWEL SEPARATOR U+180E, zero-width space/joiners and LRM/RLM
U+200B–U+200F, LINE/PARAGRAPH SEPARATOR U+2028–U+2029, bidi embeddings and overrides
U+202A–U+202E, word joiner and invisible operators U+2060–U+2064, bidi isolates U+2066–U+2069,
deprecated format controls U+206A–U+206F, ZERO WIDTH NO-BREAK SPACE U+FEFF, interlinear
annotation U+FFF9–U+FFFB, and tag characters U+E0001, U+E0020–U+E007F. (SOFT HYPHEN U+00AD is
kept: it neither reorders nor hides text.) -/
def isFormat (c : Char) : Bool :=
  let n := c.toNat
  n == 0x061C || n == 0x180E || (0x200B ≤ n && n ≤ 0x200F) || (0x2028 ≤ n && n ≤ 0x202E) ||
    (0x2060 ≤ n && n ≤ 0x2064) || (0x2066 ≤ n && n ≤ 0x206F) || n == 0xFEFF ||
    (0xFFF9 ≤ n && n ≤ 0xFFFB) || n == 0xE0001 || (0xE0020 ≤ n && n ≤ 0xE007F)

/-- **The format characters, as code point ranges.** -/
theorem isFormat_iff (c : Char) :
    isFormat c = true ↔ c.toNat = 0x061C ∨ c.toNat = 0x180E ∨
      (0x200B ≤ c.toNat ∧ c.toNat ≤ 0x200F) ∨ (0x2028 ≤ c.toNat ∧ c.toNat ≤ 0x202E) ∨
      (0x2060 ≤ c.toNat ∧ c.toNat ≤ 0x2064) ∨ (0x2066 ≤ c.toNat ∧ c.toNat ≤ 0x206F) ∨
      c.toNat = 0xFEFF ∨ (0xFFF9 ≤ c.toNat ∧ c.toNat ≤ 0xFFFB) ∨ c.toNat = 0xE0001 ∨
      (0xE0020 ≤ c.toNat ∧ c.toNat ≤ 0xE007F) := by
  simp only [isFormat, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, or_assoc]

/-- Characters that must not reach the terminal as they are: C0 controls, DEL, C1 controls
(U+0000–U+001F, U+007F–U+009F) and the format characters of `isFormat`. -/
def isControl (c : Char) : Bool :=
  c.toNat < 0x20 || (0x7F ≤ c.toNat && c.toNat ≤ 0x9F) || isFormat c

/-- **The characters kept off the screen, as code point ranges**: C0 (U+0000–U+001F), DEL
(U+007F), C1 (U+0080–U+009F) and the format characters (`isFormat_iff`). -/
theorem isControl_iff (c : Char) :
    isControl c = true ↔ c.toNat < 0x20 ∨ (0x7F ≤ c.toNat ∧ c.toNat ≤ 0x9F) ∨ isFormat c = true := by
  simp only [isControl, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, or_assoc]

/-- A character that may reach the terminal: not a control, or a newline or tab. -/
def okChar (c : Char) : Bool := !isControl c || c == '\n' || c == '\t'

/-- Visible stand-in for a control: `␀`…`␟` (U+2400–U+241F) for C0, `␡` for DEL, `�` for C1
and format characters. -/
def escapeChar (c : Char) : Char :=
  if c.toNat < 0x20 then Char.ofNat (0x2400 + c.toNat)
  else if c.toNat == 0x7F then '␡'
  else '�'

theorem controlPicture_ok : ∀ n, n < 0x20 → isControl (Char.ofNat (0x2400 + n)) = false := by
  decide

theorem escapeChar_ok (c : Char) : isControl (escapeChar c) = false := by
  unfold escapeChar
  split
  · exact controlPicture_ok _ ‹_›
  · split <;> decide

/-- Escape `c` if it is a control other than TAB. -/
def sanitizeChar (c : Char) : Char :=
  if isControl c && c != '\t' then escapeChar c else c

theorem sanitizeChar_ok (c : Char) : isControl (sanitizeChar c) = false ∨ sanitizeChar c = '\t' := by
  unfold sanitizeChar
  split
  · exact .inl (escapeChar_ok c)
  · rename_i h
    cases hc : isControl c
    · exact .inl rfl
    · right
      simpa [hc] using h

/-- Replace every control character except TAB by a visible stand-in. -/
def sanitize (s : String) : String := s.map sanitizeChar

/-- **No control character survives `sanitize`** (TAB excepted; CR and LF are escaped too). -/
theorem sanitize_ok (s : String) :
    ∀ c ∈ (sanitize s).toList, isControl c = false ∨ c = '\t' := by
  intro c hc
  simp only [sanitize, String.toList_map, List.mem_map] at hc
  obtain ⟨d, -, rfl⟩ := hc
  exact sanitizeChar_ok d

/-- `sanitize` leaves clean text unchanged. -/
theorem sanitize_clean (s : String) (h : ∀ c ∈ s.toList, isControl c = false) : sanitize s = s := by
  apply String.toList_inj.mp
  simp only [sanitize, String.toList_map]
  conv => rhs; rw [← List.map_id s.toList]
  apply List.map_congr_left
  intro c hc
  simp [sanitizeChar, h c hc]

theorem ok_of_sanitized {c : Char} (h : isControl c = false ∨ c = '\t') : okChar c = true := by
  rcases h with h | rfl
  · simp [okChar, h]
  · decide

/-! ## Styled documents -/

/-- A string that contains no control character other than `\n` and `\t`. -/
structure SafeText where
  val : String
  ok : ∀ c ∈ val.toList, okChar c = true

/-- Sanitize any string into `SafeText`. Newlines are escaped as well (`␊`): a server-chosen string
cannot start a new output line. -/
def safe (s : String) : SafeText :=
  ⟨sanitize s, fun c hc => ok_of_sanitized (sanitize_ok s c hc)⟩

/-- The text styles lbrowse uses. -/
inductive Style where
  | plain | bold | dim | yellow | green
  deriving DecidableEq, Repr

/-- The fixed SGR escape sequence of each style (empty for `plain`). -/
def Style.sgr : Style → String
  | .plain => ""
  | .bold => String.ofList ['\x1b', '[', '1', 'm']
  | .dim => String.ofList ['\x1b', '[', '2', 'm']
  | .yellow => String.ofList ['\x1b', '[', '3', '3', 'm']
  | .green => String.ofList ['\x1b', '[', '3', '2', 'm']

def sgrReset : String := String.ofList ['\x1b', '[', '0', 'm']

structure Seg where
  style : Style
  text : SafeText

/-- What lbrowse prints: styled segments. -/
abbrev Doc := List Seg

/-- A segment with sanitized text. -/
def seg (st : Style) (s : String) : Seg := ⟨st, safe s⟩

/-- Text put in a segment by `seg` has no newline: a server-chosen string stays on its line. -/
theorem seg_no_newline (st : Style) (s : String) : ∀ c ∈ (seg st s).text.val.toList, c ≠ '\n' := by
  intro c hc
  rcases sanitize_ok s c hc with h | h
  · rintro rfl; revert h; decide
  · rintro rfl; revert h; decide

/-- The line break. The only way a newline reaches the output. -/
def nl : Seg := ⟨.plain, ⟨String.singleton '\n', by simp [okChar]⟩⟩

/-- `s` followed by a line break. -/
def line (st : Style) (s : String) : Doc := [seg st s, nl]

/-- Plain output (no colours). -/
def Doc.plain (d : Doc) : String := String.join (d.map (·.text.val))

/-- Coloured output: each styled segment is wrapped in its fixed SGR code and a reset. -/
def Doc.ansi (d : Doc) : String :=
  String.join (d.map fun s => if s.style = .plain then s.text.val else s.style.sgr ++ s.text.val ++ sgrReset)

/-- **The plain output has no control character other than `\n` and `\t`**, for every document
(so for every page, title, URL, header and error message a server can send). -/
theorem Doc.plain_ok (d : Doc) : ∀ c ∈ d.plain.toList, okChar c = true := by
  intro c hc
  simp only [Doc.plain, String.toList_join, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨_, ⟨s, -, rfl⟩, hc⟩ := hc
  exact s.text.ok c hc

theorem sgr_chars (st : Style) : ∀ c ∈ st.sgr.toList, okChar c = true ∨ c = '\x1b' := by
  cases st <;> simp [Style.sgr] <;> decide

theorem sgrReset_chars : ∀ c ∈ sgrReset.toList, okChar c = true ∨ c = '\x1b' := by
  simp [sgrReset]; decide

/-- **The coloured output adds only ESC**, and every ESC comes from one of the fixed codes
`Style.sgr` / `sgrReset` (by the definition of `Doc.ansi`): page data never contributes one. -/
theorem Doc.ansi_ok (d : Doc) : ∀ c ∈ d.ansi.toList, okChar c = true ∨ c = '\x1b' := by
  intro c hc
  simp only [Doc.ansi, String.toList_join, List.mem_flatMap, List.mem_map] at hc
  obtain ⟨_, ⟨s, -, rfl⟩, hc⟩ := hc
  split at hc
  · exact .inl (s.text.ok c hc)
  · simp only [String.toList_append, List.mem_append] at hc
    rcases hc with (hc | hc) | hc
    · exact sgr_chars _ c hc
    · exact .inl (s.text.ok c hc)
    · exact sgrReset_chars c hc

/-! ## IO: the only printing functions lbrowse uses -/

/-- Colours only on a terminal, and not when `NO_COLOR` is set. -/
def useColor : IO Bool := do
  if (← IO.getEnv "NO_COLOR").isSome then return false
  (← IO.getStdout).isTty

/-- Print a document to stdout: `d.ansi` on a colour terminal, otherwise `d.plain`. -/
def emit (d : Doc) : IO Unit := do
  let out ← IO.getStdout
  out.putStr (if ← useColor then d.ansi else d.plain)
  out.flush

/-- Print a document to stderr (always plain). -/
def emitErr (d : Doc) : IO Unit := do
  let err ← IO.getStderr
  err.putStr d.plain
  err.flush

end LeanBrowse.Term
