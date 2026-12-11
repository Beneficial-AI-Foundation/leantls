# Proposed README text for LeanBrowse (branch fix/browse)

Replace the two LeanBrowse bullets in "What's proved" (`Chunked.decode_encode` and
`removeDots_no_dotdot`) with the block below, and extend the `LeanBrowse/Spec/Examples.lean` bullet
as shown at the end.

---

**LeanBrowse (`lbrowse`):**

- `Chunked.decode_encode`: decoding the chunked encoding of non-empty chunks returns their
  concatenation. It says nothing about malformed input; that is the next item.
- `Chunked.decodeRest_truncated`: a chunked body is accepted only after its zero-size last chunk,
  its trailer section and the final empty line have arrived. An accepted input cut anywhere
  before the end of the message is rejected.
- `parseResponse_content_length`: if a response without Transfer-Encoding is accepted and its
  `Content-Length` is `n`, its body has exactly `n` bytes. A shorter body is an "incomplete page"
  error. For example, the 19-byte body declared as 1000 bytes that the review found is now
  refused. Bytes after the declared length are discarded (RFC 9112 §9.6) and never read as a
  second response.
- `parseResponse_chunked`: the body of an accepted chunked response (other than 204/304) is what
  the chunked decoder returns for bytes of that response, so `decodeRest_truncated` applies.
- `finishRead_broken`, `finishRead_ok`: a page is accepted only if the bytes read pass
  `parseResponse` **and** the connection was not broken. A failed read is never shown as a page.
  For TLS this means that a TCP close without close_notify (LeanTLS's `Conn.read` reports it as an
  error) is an incomplete page. This matters for bodies that run to the end of the connection.
- `nextHop_no_downgrade`: a redirect from an https page is followed only to an https URL.
  Redirects to http are refused and shown, and the user can still open the URL with `g`. At most 8
  redirects are followed (9 requests). `fetchLoop` recurses structurally on that budget.
- `requestTarget_no_dot_segments` (with `requestTarget_no_dotdot`): for every URL, typed, linked or
  redirected to, the path lbrowse requests has no `.` or `..` segment, and no percent-encoded
  spelling of one (`%2e`, `.%2e`, `%2e.`, `%2e%2e` in any case). "Path" means the part of the
  request-target before the first `?`. The query is not a path and is sent unchanged: `/p?x=/../etc`
  requests path `/p`. Links therefore cannot climb above `/`. The old `removeDots_no_dotdot` and
  `removeDots_no_dot` are facts about a segment-list helper only.
- `requestTarget_no_crlf`, `normalizePath_visible`, `cleanHost_no_crlf`: the request-target is
  visible ASCII (space, CR, LF, controls and non-ASCII are percent-encoded). The `Host:` value
  contains only letters, digits, `-`, `.` and `_`. Text from a URL cannot add a header line or
  break the request line.
- `Html.render_no_control`: for every input, the rendered title, lines and link targets contain no
  C0 control, DEL or C1 control (ESC, CSI, OSC, BEL, CR, LF, ...), except TAB. Controls in text are
  shown as visible stand-ins (`␛`, `␇`, `�`, ...), and link targets drop them.
- `Term.Doc.plain_ok`, `screen_safe`, `dump_safe`: everything lbrowse prints is a `Doc`. A `Doc`
  is a list of segments whose text is sanitized when it is built. Its plain output (used when
  stdout is not a terminal or `NO_COLOR` is set) contains no control character except TAB and the
  line breaks lbrowse inserts itself. `Term.seg_no_newline` shows that a server string cannot start
  a new line. `Term.Doc.ansi_ok`: colour output adds only ESC, and by the definition of `Doc.ansi` every ESC belongs to one of the five fixed SGR codes.
  This covers titles, page text, links, URLs, status lines, content types and error messages, so
  a page cannot overwrite the "🔒 certificate verified" line or set the terminal title.

What is not proved: that the IO code prints only through `Term.emit`/`Term.emitErr` (checked by
reading `LBrowse.lean`, which has no other print). That close_notify is detected is LeanTLS's job
(`Conn.read`). That the bytes come from the certified server is the handshake's job; neither is
covered by these theorems. A page can still *contain* text that looks like a status line. It
appears below the real banner and cannot move the cursor. Plain-http pages are not authenticated,
so truncation of a close-delimited http body cannot be detected. The banner says
"plain HTTP · not encrypted".

Hardening without a theorem: responses over 32 MiB are refused, URL hosts must be plain DNS
names/IPv4 literals and ports 1–65535, and interim 1xx responses are skipped. Invalid or
conflicting `Content-Length` values are errors. `tlsget` sanitizes its output on a terminal,
writes raw bytes to a pipe, and exits 1 with "INCOMPLETE response" if the connection broke before
close_notify.

---

Spec file bullet:

- `LeanBrowse/Spec/Examples.lean`: URL resolution, chunked decoding, HTTP response parsing and
  HTML rendering. It also has one case for each closed hole: a short `Content-Length` body,
  unterminated chunked bodies, ESC/BEL/CSI in titles and text, controls in hrefs, CRLF in a link,
  percent-encoded `..`, backslash paths, query vs path, bad hosts and ports, and an https → http
  redirect (`native_decide`).
