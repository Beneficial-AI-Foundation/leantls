import LeanTLS
import LeanTLS.Client
import LeanBrowse.Term
import LeanBrowse.Url
import LeanBrowse.Screen
import LeanBrowse.Cli
open LeanTLS

/-- Read until close_notify. Returns the bytes and, if the connection broke first (TCP EOF without
close_notify, bad record, alert, ...), the error. -/
partial def readToEnd (c : Conn) (acc : ByteArray := .empty) : IO (ByteArray × Option String) := do
  let d? ← try c.read catch e => return (acc, some (toString e))
  match d? with
  | some d => readToEnd c (acc ++ d)
  | none => return (acc, none)

def usage : String := "usage: tlsget [--insecure] HOST [PATH] [PORT]   (tlsget --help for more)"

/-- What `tlsget --help` prints. -/
def helpLines : List String := [
  "usage: tlsget [--insecure] HOST [PATH] [PORT]",
  "HTTPS GET of PATH (default /) from HOST on PORT (default 443) over TLS 1.3 with LeanTLS.",
  "The raw HTTP response goes to stdout; the connection summary and errors go to stderr.",
  "  HOST        a host name or IPv4 address, not a URL: tlsget example.com /about",
  "  --insecure  do not check the server's certificate (testing only)",
  "  --help      show this help",
  "  --version   show the version",
  "  --          end of options: HOST, PATH and PORT follow, even if one starts with -",
  "Exit codes: 0 the server ended with close_notify, 1 error, 2 bad arguments,",
  "3 the server closed TCP without close_notify (the response may be cut off)."]

/-- `tlsget [--insecure] HOST [PATH] [PORT]` — HTTPS GET over LeanTLS; prints the raw response.
On a terminal, control characters in the response are shown as visible stand-ins; piped output
is the raw bytes. tlsget does not parse HTTP, so only TLS close_notify tells it that the response
is complete (RFC 8446 §6.1).

Exit codes:
* 0 — the server ended the connection with close_notify: everything it sent was printed.
* 1 — error: connection, handshake or certificate failure, or the stream broke with a TLS error
  (bad record MAC, alert, ...) after the bytes printed.
* 2 — usage error, unknown option, a URL instead of a host name, invalid host name or port.
* 3 — the server closed TCP without close_notify (`LeanTLS.truncationError`). The bytes printed
  may be the whole response (many servers, Google for example, close this way after a complete
  HTTP response) or a truncated one; tlsget cannot tell which. `lbrowse` decides by HTTP framing. -/
def main (args : List String) : IO UInt32 := do
  -- Options come before `--`; what follows it is HOST, PATH and PORT even if it starts with `-`.
  let (opts, after) := args.span (· != "--")
  let insecure := opts.contains "--insecure"
  let err (s : String) : IO Unit := LeanBrowse.Term.emitErr (LeanBrowse.Term.line .plain s)
  if opts.contains "--help" || opts.contains "-h" then
    LeanBrowse.Term.emit (helpLines.flatMap (LeanBrowse.Term.line .plain)); return 0
  if opts.contains "--version" then
    LeanBrowse.Term.emit (LeanBrowse.Term.line .plain s!"tlsget {LeanBrowse.Cli.version} (LeanTLS)")
    return 0
  let named := opts.filter (· != "--insecure")
  if let some o := (named.take 2).find? (·.startsWith "-") then
    err s!"[leantls] unknown option: {o}"; err usage; return 2
  match named ++ after.drop 1 with
  | host :: rest =>
    let path := rest.headD "/"
    let portArg := (rest.drop 1).head?
    let some port := portArg.elim (some 443) (fun p => if p.all Char.isDigit then p.toNat? else none) | err s!"[leantls] invalid port: {portArg.getD ""}"; return 2
    if LeanBrowse.Cli.hasText host "://" then
      let hint := match LeanBrowse.dropPrefixCI host "https://", LeanBrowse.parseUrl host with
        | some _, some u =>
          let p := if u.path.all (fun (c : Char) => c.isAlphanum || "/._~%-".contains c) then u.path
            else "'" ++ u.path.replace "'" "'\\''" ++ "'"
          s!"; try: tlsget {u.host} {p}" ++ (if u.port == 443 then "" else s!" {u.port}")
        | _, _ => ""
      err s!"[leantls] tlsget takes a host name, not a URL: {host}{hint}"; return 2
    -- no CR/LF/space can reach the request: reject such hosts, percent-encode the path
    if host.isEmpty || !(host.all LeanBrowse.hostChar) then
      err s!"[leantls] invalid host name: {host}"; return 2
    if let some why := LeanBrowse.Cli.hostTooLong? host then err s!"[leantls] {why}"; return 2
    if port == 0 || port > 65535 then err s!"[leantls] invalid port: {port}"; return 2
    let target := LeanBrowse.normalizePath (if path.startsWith "/" then path else "/" ++ path)
    try
      let c ← LeanTLS.connect host port.toUInt16 (insecure := insecure)
      let auth := if c.verified then
          s!"certificate verified ({c.peerCerts.length} in chain)"
        else "certificate NOT verified (--insecure)"
      err s!"[leantls] TLS 1.3 with {host}: {TLS13.suiteName c.cipherSuite}, {c.group}; {auth}"
      c.writeString s!"GET {target} HTTP/1.1\r\nHost: {host}\r\nUser-Agent: leantls/0.2\r\nConnection: close\r\n\r\n"
      let (body, broken) ← readToEnd c
      c.close
      let out ← IO.getStdout
      if ← out.isTty then
        out.putStr (LeanBrowse.Term.Doc.plain
          ((LeanBrowse.plainLines (LeanBrowse.decodeText body)).toList.flatMap (LeanBrowse.Term.line .plain)))
      else
        out.write body
      out.flush
      match broken with
      | some e =>
        if e == truncationError then
          err s!"[leantls] note: the server closed TCP without TLS close_notify after {body.size} bytes \
            (RFC 8446 §6.1). tlsget does not parse HTTP framing, so the response may be complete or \
            truncated. Exit code 3."
          return 3
        err s!"[leantls] INCOMPLETE response: the connection broke before TLS close_notify ({e}). Exit code 1."
        return 1
      | none => return 0
    catch e =>
      err s!"[leantls] {LeanBrowse.Cli.explain (some (host, port)) (toString e)}"
      return 1
  | [] => err usage; return 2
