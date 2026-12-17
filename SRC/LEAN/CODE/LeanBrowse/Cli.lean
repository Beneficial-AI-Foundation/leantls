/-!
# The command line of `tlsget` and `lbrowse`

What the two programs share: the version that `--version` prints, the length limits of a DNS
name, and plain words for the connection errors people meet most often. Errors that are not
recognised here are shown unchanged.
-/
namespace LeanBrowse.Cli

/-- The LeanTLS version, as in `lakefile.toml` (`SRC/TEST/run.sh` checks that the two agree). -/
def version : String := "0.3.0"

/-- `s` contains `t`. -/
def hasText (s t : String) : Bool := decide ((s.splitOn t).length > 1)

/-- Why `host` cannot be looked up, if it is longer than DNS allows: at most 253 characters, and
at most 63 between two dots (RFC 1035 §2.3.4). The resolver would only say "invalid argument". -/
def hostTooLong? (host : String) : Option String :=
  if host.length > 253 then
    some s!"invalid host name: {host.length} characters, DNS allows at most 253"
  else if (host.splitOn ".").any (fun part => decide (part.length > 63)) then
    some "invalid host name: a part between two dots is longer than the 63 characters DNS allows"
  else none

/-- Plain words for the connection error `e` (the text of the `IO.Error`). `dest` is the host and
port that were asked for, when the caller knows them. Only the whole text of these errors matches:
`no such thing (error code: 111, connection refused)` (61 on macOS), `unknown node or service
(error code: 3008)`, `temporary failure (error code: 3001)`, and the handshake's
`TLS: record_overflow: record too long`. A message that only quotes such words (a server's status
line, a redirect address, a server's alert) is returned unchanged, as is any other error. -/
def explain (dest : Option (String × Nat)) (e : String) : String :=
  if e.startsWith "no such thing (error code: " && e.endsWith ", connection refused)" then
    match dest with
    | some (h, p) => s!"connection refused by {h}:{p} (nothing accepts connections on that port)"
    | none => "connection refused (nothing accepts connections on that port)"
  else if e.startsWith "unknown node or service (error code: " then
    match dest with
    | some (h, _) => s!"unknown host name: {h} (no address found for it)"
    | none => "unknown host name (no address found for it)"
  else if e.startsWith "temporary failure (error code: " then
    match dest with
    | some (h, _) => s!"could not look up {h}: the DNS lookup failed for now (no network connection, or the name server is failing)"
    | none => "could not look up the host name: the DNS lookup failed for now (no network connection, or the name server is failing)"
  else if e == "TLS: record_overflow: record too long" then
    match dest with
    | some (h, p) => s!"{e} (the reply is not TLS: is {h}:{p} a plain-HTTP port?)"
    | none => s!"{e} (the reply is not TLS: is it a plain-HTTP port?)"
  else e

end LeanBrowse.Cli
