import LeanBrowse.Http
import LeanBrowse.Html
import LeanBrowse.Screen
/-!
# Specs: browser behaviour on concrete inputs

Former unit tests, stated as theorems. General properties are proved next to the code:
`Chunked.decode_encode`, `Chunked.decodeRest_truncated`, `parseResponse_content_length`,
`parseResponse_chunked`, `finishRead_broken`, `framing_complete_shown`,
`readLoopStep_broken_incomplete`, `readLoopStep_failed_complete`, `readResultOf_closed`,
`closeDelimited_not_complete`, `nextHop_no_downgrade`, `requestTarget_no_dot_segments`,
`requestTarget_no_dot_spellings`, `Term.isControl_iff`,
`requestTarget_no_crlf`, `cleanHost_no_crlf`, `Html.render_no_control`, `Term.Doc.plain_ok`,
`removeDots_no_dotdot`, `removeDots_no_dot`, and the totality of the HTML tokenizer (structural
recursion, no `partial`).

All examples here operate on `String`s, whose library functions are defined by well-founded
recursion that the kernel does not unfold, so they are checked with `native_decide`
(trusts Lean's compiler in addition to the kernel).
-/
namespace LeanBrowse.Spec
open LeanBrowse

/-! ## URLs -/

theorem parse_full :
    parseUrl "HTTPS://Example.COM:8443/a/./b/../c?x=1#frag" =
    some { scheme := "https", host := "example.com", port := 8443, path := "/a/c?x=1" } := by
  native_decide

theorem parse_bare_host :
    parseUrl "example.com" =
    some { scheme := "https", host := "example.com", port := 443, path := "/" } := by
  native_decide

theorem parse_http_query_only :
    parseUrl "http://h.org?q" = some { scheme := "http", host := "h.org", port := 80, path := "/?q" } := by
  native_decide

def base : Url := { scheme := "https", host := "x.org", port := 443, path := "/a/d/e?old" }

theorem resolve_relative :
    (resolve base "../b/c").map (·.path) = some "/a/b/c" := by native_decide

theorem resolve_sibling :
    (resolve base "f.html#top").map (·.path) = some "/a/d/f.html" := by native_decide

theorem resolve_root :
    (resolve base "/z").map (·.path) = some "/z" := by native_decide

theorem resolve_query :
    (resolve base "?new").map (·.path) = some "/a/d/e?new" := by native_decide

theorem resolve_cannot_escape_root :
    (resolve base "../../../../etc/passwd").map (·.path) = some "/etc/passwd" := by native_decide

theorem resolve_scheme_relative :
    resolve base "//cdn.y.net/lib.js" =
    some { scheme := "https", host := "cdn.y.net", port := 443, path := "/lib.js" } := by
  native_decide

theorem resolve_mailto : resolve base "mailto:a@b.c" = none := by native_decide
theorem resolve_javascript : resolve base "javascript:void(0)" = none := by native_decide

theorem resolve_absolute_http :
    resolve base "http://other.org/p" =
    some { scheme := "http", host := "other.org", port := 80, path := "/p" } := by
  native_decide

/-! ## chunked coding -/

/-- RFC-style example with a chunk extension and a trailer. -/
theorem chunked_example :
    Chunked.decode "4\r\nWiki\r\n5;ext=1\r\npedia\r\n0\r\nX-Trailer: 1\r\n\r\n".toUTF8.toList =
    some "Wikipedia".toUTF8.toList := by
  native_decide

theorem chunked_rejects_truncated :
    Chunked.decode "5\r\nab".toUTF8.toList = none := by
  native_decide

/-! ## HTTP responses -/

theorem response_chunked :
    (parseResponse ("HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n" ++
      "Content-Type: text/html\r\n\r\n3\r\nabc\r\n0\r\n\r\n").toUTF8).toOption.map
      (fun r => (r.status, r.header? "content-type", r.body.toList)) =
    some (200, some "text/html", "abc".toUTF8.toList) := by
  native_decide

theorem response_content_length :
    (parseResponse "HTTP/1.1 404 Not Found\r\ncontent-length: 2\r\n\r\nhi-extra".toUTF8).toOption.map
      (fun r => (r.status, r.reason, r.body.toList)) =
    some (404, "Not Found", "hi".toUTF8.toList) := by
  native_decide

/-! ## HTML rendering -/

theorem render_basic :
    Html.render ("<!doctype html><html><head><title> Hello\n World </title>" ++
      "<style>p{color:red}</style></head><body><h1>Big &amp; bold</h1>" ++
      "<p>See <a href=\"/docs\">the docs</a> or <a href='#x'>here</a>.</p>" ++
      "<script>if (a < b) document.write('<p>no</p>')</script>" ++
      "<ul><li>one</li><li>two &lt;3</li></ul><!-- hidden --><p>caf&#233; &#x2713;</p></body></html>") =
    { title := "Hello World"
      lines := #["# Big & bold", "", "See the docs[1] or here.", "", "  • one", "  • two <3", "",
                 "café ✓"]
      links := #["/docs"] } := by
  native_decide

theorem render_pre_keeps_lines :
    (Html.render "<pre>a  b\n  c</pre>").lines = #["a  b", "  c"] := by
  native_decide

theorem render_unclosed_garbage_terminates :
    (Html.render "<<<a href=\"x\"<p <!-- never closed").links = #["x"] := by
  native_decide

theorem wrap_example :
    Html.wrap 10 "aaa bbb ccc ddd" = ["aaa bbb", "ccc ddd"] := by
  native_decide

/-! ## Holes found in review, now closed -/

/-- A 19-byte body declared as 1000 bytes is an incomplete page, not a short one. -/
theorem response_short_content_length :
    (parseResponse ("HTTP/1.1 200 OK\r\nContent-Length: 1000\r\n\r\n" ++
      "<p>only 19 bytes</p>").toUTF8).toOption.isNone = true := by
  native_decide

theorem response_bad_content_length :
    (parseResponse "HTTP/1.1 200 OK\r\nContent-Length: 1_0\r\n\r\n0123456789".toUTF8).toOption.isNone = true := by
  native_decide

theorem response_conflicting_content_length :
    (parseResponse "HTTP/1.1 200 OK\r\nContent-Length: 2\r\nContent-Length: 3\r\n\r\nabc".toUTF8).toOption.isNone = true := by
  native_decide

/-- A chunked body cut at a chunk boundary (no zero-size last chunk) is refused ... -/
theorem chunked_rejects_no_last_chunk :
    Chunked.decode "3\r\nabc\r\n".toUTF8.toList = none := by
  native_decide

/-- ... and so is one whose final CRLF is missing. -/
theorem chunked_rejects_no_final_crlf :
    Chunked.decode "3\r\nabc\r\n0\r\n".toUTF8.toList = none := by
  native_decide

theorem response_chunked_truncated :
    (parseResponse "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n3\r\nabc\r\n".toUTF8).toOption.isNone
      = true := by
  native_decide

/-! ### Missing close_notify after a complete response (`readLoopStep`, `framing_complete_shown`) -/

/-- A response complete by Content-Length stops the read loop at once (a TCP EOF without
close_notify that follows is never read) ... -/
theorem loop_stops_at_content_length :
    (readLoopStep .empty (.data "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok".toUTF8)).2
      = some .complete := by
  native_decide

/-- ... and so does a chunked response once its last chunk and final CRLF arrived ... -/
theorem loop_stops_at_chunked_end :
    (readLoopStep .empty (.data "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n2\r\nok\r\n0\r\n\r\n".toUTF8)).2
      = some .complete := by
  native_decide

/-- ... but not before (the stream then breaks: a truncation, "incomplete page") ... -/
theorem loop_continues_short_body :
    (readLoopStep .empty (.data "HTTP/1.1 200 OK\r\nContent-Length: 5\r\n\r\nok".toUTF8)).2 = none := by
  native_decide

/-- ... and never for a close-delimited body, which needs a clean end (close_notify). -/
theorem loop_continues_close_delimited :
    (readLoopStep .empty (.data "HTTP/1.1 200 OK\r\n\r\nok".toUTF8)).2 = none := by
  native_decide

/-- An interim 103 response is skipped. -/
theorem response_skips_interim :
    (parseResponse "HTTP/1.1 103 Early Hints\r\nLink: </s.css>\r\n\r\nHTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok".toUTF8).toOption.map
      (fun r => (r.status, r.body.toList)) = some (200, "ok".toUTF8.toList) := by
  native_decide

/-- ESC/BEL/CSI in a title or text are shown as visible stand-ins, never sent to the terminal. -/
theorem render_escapes_controls :
    Html.render "<title>a&#27;]0;pwned&#7;</title><p>x&#27;[2Jy&#155;z</p>" =
    { title := "a␛]0;pwned␇", lines := #["x␛[2Jy�z"], links := #[] } := by
  native_decide

theorem render_href_controls_removed :
    (Html.render "<a href=\"/a&#10;b&#27;c\x1bd\">x</a> <a href='/?a=1&amp;b=2'>y</a>").links =
      #["/abcd", "/?a=1&b=2"] := by
  native_decide

/-- The query is not the path: `/p?x=/../../etc` requests path `/p`, query untouched. -/
theorem request_query_not_path :
    requestTarget { scheme := "https", host := "x.org", port := 443, path := "/p?x=/../../etc" } =
      "/p?x=/../../etc" := by
  native_decide

theorem request_pct_dotdot_removed :
    (parseUrl "https://x.org/a/%2e%2E/.%2e/b/%2E/c").map (·.path) = some "/b/c" := by
  native_decide

theorem request_backslash_dotdot_removed :
    (resolve base "..\\..\\..\\etc").map (·.path) = some "/etc" := by
  native_decide

/-- CR, LF and space in a link cannot reach the request line. -/
theorem request_crlf_encoded :
    (resolve base "x/a b\r\nX-Injected: 1").map requestTarget =
      some "/a/d/x/a%20b%0D%0AX-Injected:%201" := by
  native_decide

theorem request_head_example :
    requestHead { scheme := "https", host := "x.org", port := 8443, path := "/é" } =
    "GET /%C3%A9 HTTP/1.1\r\nHost: x.org:8443\r\nUser-Agent: LeanBrowse/0.1 (LeanTLS)\r\n" ++
    "Accept: text/html,text/plain;q=0.9,*/*;q=0.5\r\nAccept-Encoding: identity\r\n" ++
    "Connection: close\r\n\r\n" := by
  native_decide

theorem parse_rejects_bad_host : parseUrl "https://ev il.org/" = none := by native_decide
theorem parse_rejects_big_port : parseUrl "https://x.org:70000/" = none := by native_decide

def redirectTo (loc : String) : Response :=
  { status := 302, reason := "Found", headers := [("Location", loc)], body := .empty }

theorem redirect_https_to_http_refused :
    (match nextHop base (redirectTo "http://x.org/") with | .refuse _ => true | _ => false) = true := by
  native_decide

theorem redirect_https_to_https_followed :
    nextHop base (redirectTo "/z") = .follow { base with path := "/z" } := by
  native_decide

/-! ## A failed read after a complete message -/

/-- A complete chunked response followed by a stray byte is complete by its framing; a TCP EOF
without close_notify after it (a failed read) ends the page as complete, and the page is the
decoded body (`readLoopStep_failed_complete`). -/
theorem chunked_then_stray_complete :
    let raw := "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\na\r\n0\r\n\r\nX".toUTF8
    messageComplete raw = true ∧
      readLoopStep raw (.failed "TLS: connection closed without close_notify") = (raw, some .complete) ∧
      (finishRead raw .complete).toOption.map (·.body.toList) = some [0x61] := by
  native_decide

/-- The same response cut inside the body is still a truncation. -/
theorem chunked_cut_broken :
    let raw := "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n1\r\na\r\n".toUTF8
    messageComplete raw = false ∧
      readLoopStep raw (.failed "eof") = (raw, some (.broken "eof")) := by
  native_decide

end LeanBrowse.Spec
