import LeanBrowse.Http
import LeanBrowse.Html
import LeanBrowse.Term
/-!
# What lbrowse shows

Pure functions from a loaded page to the `Term.Doc` the IO layer prints. Every string that came
from the network (title, page lines, link targets, URL, status, content type, TLS group, error
text) enters a `Doc` only through `Term.seg`, which sanitizes it. So `Doc.plain_ok` applies to all
output: `screen_safe` below.
-/
namespace LeanBrowse
open Term

structure View where
  url : Url
  page : Html.Page
  lines : Array String      -- wrapped
  status : Nat
  transport : Transport

/-- Lines of a `text/plain` body (a trailing CR of each line is dropped). -/
def plainLines (text : String) : Array String :=
  (text.splitOn "\n").toArray.map fun l =>
    if l.endsWith "\r" then String.ofList l.toList.dropLast else l

/-- Render a response body according to its content type. -/
def pageOf (ct : String) (body : ByteArray) : Html.Page :=
  let ct := ct.toLower
  let text := decodeText body
  if ct.startsWith "text/html" || ct.contains "xhtml" then Html.render text
  else if ct.startsWith "text/" then { title := "", lines := plainLines text, links := #[] }
  else { title := "", lines := #[s!"[{ct} — {body.size} bytes, not displayed]"], links := #[] }

def bannerDoc (v : View) : Doc :=
  let title := if v.page.title.isEmpty then v.url.toString else v.page.title
  let t := v.transport
  let sec := if t.tls && t.verified then
      seg .green s!"🔒 TLS 1.3 · ChaCha20-Poly1305 · {t.group} · certificate verified ({t.certCount} in chain)"
    else if t.tls then
      seg .yellow s!"TLS 1.3 · ChaCha20-Poly1305 · {t.group} · ⚠ certificate NOT verified (--insecure)"
    else seg .yellow "plain HTTP · not encrypted"
  [seg .bold ("━━ " ++ title), nl, seg .dim s!"{v.url} · {v.status}", nl, sec, nl]

def linesDoc (v : View) (start n : Nat) : Doc :=
  (v.lines.extract start (start + n)).toList.flatMap (line .plain)

/-- The link list; `resolved` shows absolute URLs. -/
def linksDoc (v : View) (resolved : Bool) : Doc :=
  v.page.links.toList.zipIdx.flatMap fun (h, i) =>
    let shown := if resolved then ((resolve v.url h).map toString).getD h else h
    line .plain s!"  [{i + 1}] {shown}"

def helpText : String :=
  "Enter: next page · <n>: follow link n · g <url>: go · b: back · l: list links · r: reload · \
   t: top · q: quit"

/-- Everything `lbrowse --dump` prints. -/
def dumpDoc (v : View) : Doc :=
  bannerDoc v ++ v.lines.toList.flatMap (line .plain) ++
    (if v.page.links.isEmpty then [] else [nl] ++ line .plain "Links:" ++ linksDoc v true)

def errorDoc (msg : String) : Doc := line .yellow s!"  error: {msg}"

/-- **Nothing a server sends can put a control character on the screen**: for every document
lbrowse builds (banner, page lines, links, errors), the plain output contains no control character
other than the line breaks lbrowse itself inserts (`nl`) and TAB. -/
theorem screen_safe (d : Doc) : ∀ c ∈ d.plain.toList, okChar c = true := Doc.plain_ok d

/-- The `--dump` output for any page. -/
theorem dump_safe (v : View) : ∀ c ∈ (dumpDoc v).plain.toList, okChar c = true := Doc.plain_ok _

end LeanBrowse
