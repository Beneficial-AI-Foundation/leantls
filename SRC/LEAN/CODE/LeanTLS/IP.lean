import LeanTLS.Bytes
/-!
# IP address literals (RFC 6066 §3, RFC 6125 §6.2.1, RFC 5280 §4.2.1.6)

A host given as an IP address is not a DNS name:
* the client sends no `server_name` (SNI) for it (RFC 6066 §3: "Literal IPv4 and IPv6 addresses
  are not permitted in HostName"), see `TLS13.serverNameExt`;
* it is matched only against `iPAddress` entries of `subjectAltName` (4 or 16 bytes), never against
  a `dNSName`, see `X509.nameOk`.

`hostIP` parses dotted-quad IPv4 (four decimal labels 0–255, no leading zeros) and IPv6 (hex
groups, at most one `::`, optionally in `[...]`). `isIPLiteral` is true for every host `hostIP`
parses, and also for hosts that look numeric but do not parse (a `:` anywhere, or an all-digit
last label such as `1.2.3.04` or `999.1.1.1`): those match no certificate name at all.

Written over `List Char` with structural recursion only, so the kernel can evaluate it.
-/
namespace LeanTLS.IP

/-- Split at every occurrence of `sep` (structural). -/
def splitAt (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: cs =>
    match splitAt sep cs with
    | [] => [[c]]   -- unreachable: `splitAt` never returns `[]`
    | p :: ps => if c = sep then [] :: p :: ps else (c :: p) :: ps

def isDigit (c : Char) : Bool := '0' ≤ c && c ≤ '9'

def hexVal (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 55)
  else none

/-- Decimal value of a non-empty all-digit list. -/
def decVal (cs : List Char) : Option Nat :=
  if cs.isEmpty || !cs.all isDigit then none
  else some (cs.foldl (fun acc c => acc * 10 + (c.toNat - 48)) 0)

/-- One IPv4 label: 1–3 digits, no leading zero (except `0` itself), value ≤ 255. -/
def v4Octet (cs : List Char) : Option Nat :=
  if cs.length > 3 then none
  else if cs.length > 1 && cs.head? = some '0' then none
  else match decVal cs with
    | some v => if v ≤ 255 then some v else none
    | none => none

/-- Dotted-quad IPv4 → 4 bytes. -/
def parseIPv4 (cs : List Char) : Option ByteArray :=
  match splitAt '.' cs with
  | [a, b, c, d] => do
    let a ← v4Octet a; let b ← v4Octet b; let c ← v4Octet c; let d ← v4Octet d
    pure ⟨#[a.toUInt8, b.toUInt8, c.toUInt8, d.toUInt8]⟩
  | _ => none

/-- One IPv6 group: 1–4 hex digits. -/
def v6Group (cs : List Char) : Option Nat :=
  if cs.isEmpty || cs.length > 4 then none
  else cs.foldlM (fun acc c => (hexVal c).map (acc * 16 + ·)) 0

/-- Groups separated by single colons; the empty list for an empty side of `::`. -/
def v6Groups (cs : List Char) : Option (List Nat) :=
  if cs.isEmpty then some [] else (splitAt ':' cs).mapM v6Group

/-- Split at the first `::`, if any: `(before, some after)`. -/
def splitDouble : List Char → List Char × Option (List Char)
  | ':' :: ':' :: rest => ([], some rest)
  | c :: rest => let (a, b) := splitDouble rest; (c :: a, b)
  | [] => ([], none)

def groupsToBytes (gs : List Nat) : ByteArray :=
  ⟨(gs.flatMap fun g => [(g / 256).toUInt8, g.toUInt8]).toArray⟩

/-- IPv6 → 16 bytes (eight groups, or fewer with exactly one `::`). Embedded IPv4 is not
    accepted (such a host is still an IP literal and matches nothing). -/
def parseIPv6 (cs : List Char) : Option ByteArray :=
  match splitDouble cs with
  | (all, none) => do
    let gs ← v6Groups all
    if gs.length = 8 then pure (groupsToBytes gs) else none
  | (l, some r) => do
    if (splitDouble r).2.isSome then none   -- a second `::`
    let gl ← v6Groups l
    let gr ← v6Groups r
    if gl.length + gr.length ≤ 7 then
      pure (groupsToBytes (gl ++ List.replicate (8 - gl.length - gr.length) 0 ++ gr))
    else none

/-- Drop one pair of enclosing brackets (`[::1]` → `::1`). -/
def unbracket (cs : List Char) : List Char :=
  match cs with
  | '[' :: rest => if rest.getLast? = some ']' then rest.dropLast else cs
  | _ => cs

/-- The address bytes if `host` is an IPv4 or IPv6 literal. -/
def hostIP (host : String) : Option ByteArray :=
  let cs := unbracket host.toList
  if cs.contains ':' then parseIPv6 cs else parseIPv4 cs

/-- The last non-empty `.`-label of a host is all digits. -/
def lastLabelNumeric (cs : List Char) : Bool :=
  match ((splitAt '.' cs).filter (!·.isEmpty)).getLast? with
  | some l => l.all isDigit
  | none => false

/-- `host` is (or looks like) an IP address literal, not a DNS name. -/
def isIPLiteral (host : String) : Bool :=
  (hostIP host).isSome || host.toList.contains ':' || lastLabelNumeric host.toList

/-- Every host `hostIP` parses is an IP literal. -/
theorem isIPLiteral_of_hostIP {host : String} {ip : ByteArray} (h : hostIP host = some ip) :
    isIPLiteral host = true := by
  simp [isIPLiteral, h]

/-- A host that is not an IP literal does not parse as an address. -/
theorem hostIP_none_of_not_literal {host : String} (h : isIPLiteral host = false) :
    hostIP host = none := by
  cases hh : hostIP host with
  | none => rfl
  | some ip => rw [isIPLiteral_of_hostIP hh] at h; cases h

/-- Known answers (kernel): addresses parse to their bytes; names and malformed numerics do not
    parse; numeric-looking malformed hosts are still IP literals. -/
theorem hostIP_examples :
    hostIP "127.0.0.1" = some ⟨#[127, 0, 0, 1]⟩ ∧
    hostIP "[::1]" = some ⟨#[0,0,0,0, 0,0,0,0, 0,0,0,0, 0,0,0,1]⟩ ∧
    hostIP "2001:db8::8:800:200c:417a" =
      some ⟨#[0x20,0x01, 0x0d,0xb8, 0,0, 0,0, 0,8, 8,0, 0x20,0x0c, 0x41,0x7a]⟩ ∧
    hostIP "example.com" = none ∧ hostIP "1.2.3.04" = none ∧ hostIP "256.1.1.1" = none ∧
    hostIP "1::2::3" = none ∧
    isIPLiteral "example.com" = false ∧ isIPLiteral "a.b" = false ∧
    isIPLiteral "1.2.3.04" = true ∧ isIPLiteral "10.0.0.1" = true := by
  decide +kernel

end LeanTLS.IP
