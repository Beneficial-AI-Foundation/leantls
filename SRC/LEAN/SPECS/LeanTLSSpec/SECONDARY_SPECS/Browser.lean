import LeanBrowse
/-!
# Secondary specs: the lbrowse browser

Each statement is the statement of the theorem it names in `SRC/LEAN/CODE/LeanBrowse`, copied
word for word; the theorem proves it (`LeanBrowse.BrowserProofs`).
-/

namespace LeanBrowse.BrowserSpec
open LeanBrowse Term

/--SECONDARY SPEC
The plain text of every document lbrowse builds contains no control character other than
line breaks and TAB. Proved by `LeanBrowse.screen_safe`.
-/
def screen_safe : Prop :=
  ∀ (d : Doc), ∀ c ∈ d.plain.toList, okChar c = true

/--SECONDARY SPEC
The plain text of every document lbrowse builds contains no format character (bidi override,
isolate, mark, zero-width). Proved by `LeanBrowse.screen_no_format`.
-/
def screen_no_format : Prop :=
  ∀ (d : Doc), ∀ c ∈ d.plain.toList, isFormat c = false

/--SECONDARY SPEC
The `--dump` output for any page contains no control character other than line breaks and TAB.
Proved by `LeanBrowse.dump_safe`.
-/
def dump_safe : Prop :=
  ∀ (v : View), ∀ c ∈ (dumpDoc v).plain.toList, okChar c = true

/--SECONDARY SPEC
No segment of the request path is `.` or `..` in any spelling (`%2e`, `.%2e`, `%2e.`, `%2e%2e`,
any case). Proved by `LeanBrowse.requestTarget_no_dot_spellings`.
-/
def requestTarget_no_dot_spellings : Prop :=
  ∀ (u : Url), ∀ seg ∈ requestPathSegs (requestTarget u), seg ≠ ['.'] ∧
    seg.map Char.toLower ∉ [['%', '2', 'e'], ['.', '.'], ['.', '%', '2', 'e'], ['%', '2', 'e', '.'],
      ['%', '2', 'e', '%', '2', 'e']]

/--SECONDARY SPEC
The request target contains no CR, LF or space. Proved by `LeanBrowse.requestTarget_no_crlf`.
-/
def requestTarget_no_crlf : Prop :=
  ∀ (u : Url), ∀ c ∈ (requestTarget u).toList, c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ ' '

/--SECONDARY SPEC
The host name sent in a request contains no CR, LF, space or colon. Proved by
`LeanBrowse.cleanHost_no_crlf`.
-/
def cleanHost_no_crlf : Prop :=
  ∀ (h : String), ∀ c ∈ (cleanHost h).toList, c ≠ '\r' ∧ c ≠ '\n' ∧ c ≠ ' ' ∧ c ≠ ':'

/--SECONDARY SPEC
Decoding the chunked encoding of non-empty chunks gives their concatenation. Proved by
`LeanBrowse.Chunked.decode_encode`.
-/
def chunked_decode_encode : Prop :=
  ∀ (chunks : List (List UInt8)), (∀ c ∈ chunks, c ≠ []) →
    Chunked.decode (Chunked.encode chunks) = some chunks.flatten

end LeanBrowse.BrowserSpec
