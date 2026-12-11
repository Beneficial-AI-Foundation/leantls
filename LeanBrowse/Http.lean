import LeanTLS.Client
import LeanBrowse.Url
import LeanBrowse.Chunked
import LeanBrowse.ChunkedBytes
/-!
# HTTP/1.1 client over LeanTLS (https) or plain TCP (http)
-/
namespace LeanBrowse
open LeanTLS

structure Response where
  status : Nat
  reason : String
  headers : List (String × String)
  body : ByteArray

def Response.header? (r : Response) (name : String) : Option String :=
  (r.headers.find? (fun (k, _) => lower k == lower name)).map (·.2)

/-- Index of the first `\r\n\r\n`. -/
def findHeaderEnd (b : ByteArray) : Option Nat := Id.run do
  for i in [0:b.size - 3] do
    if b.get! i == 13 && b.get! (i+1) == 10 && b.get! (i+2) == 13 && b.get! (i+3) == 10 then
      return some i
  return none

def latin1 (b : ByteArray) : String := String.ofList (b.toList.map fun x => Char.ofNat x.toNat)

def decodeText (b : ByteArray) : String := (String.fromUTF8? b).getD (latin1 b)

/-- All values of a header field (in order). -/
def Response.headerAll (r : Response) (name : String) : List String :=
  r.headers.filterMap fun (k, v) => if lower k == lower name then some v else none

/-- Transfer-Encoding names `chunked`. -/
def Response.isChunked (r : Response) : Bool :=
  ((r.header? "transfer-encoding").map lower).any (·.contains "chunked")

/-- A non-empty string of ASCII digits (the only valid Content-Length, RFC 9110 §8.6). -/
def isDigits (s : String) : Bool := !s.isEmpty && s.all Char.isDigit

/-- Responses larger than this are refused (bounds memory use). -/
def maxResponseSize : Nat := 32 * 1024 * 1024

/-- Parse a status line and header block: the response (with empty body) and the bytes after
the blank line. -/
def parseHead (raw : ByteArray) : Except String (Response × ByteArray) :=
  match findHeaderEnd raw with
  | none => .error "incomplete page: the response headers never finished"
  | some i =>
    let head := latin1 (raw.extract 0 i)
    let lines := head.splitOn "\r\n"
    let statusLine := lines.headD ""
    let parts := statusLine.splitOn " "
    match (parts.getD 1 "").toNat? with
    | none => .error s!"bad status line: {statusLine}"
    | some status =>
      if !(parts.headD "").startsWith "HTTP/" || status < 100 || status > 999 then
        .error s!"bad status line: {statusLine}"
      else
        let headers := (lines.drop 1).filterMap fun l =>
          match l.splitOn ":" with
          | k :: v => some (k.trimAscii.toString, (":".intercalate v).trimAscii.toString)
          | [] => none
        .ok ({ status, reason := " ".intercalate (parts.drop 2), headers, body := .empty },
             raw.extract (i + 4) raw.size)

/-- Delimit the body (RFC 9112 §6.3). Bytes after the end of the message are discarded
(RFC 9112 §9.6 allows this; they are never treated as another response).

* 204 and 304 have no body.
* `Transfer-Encoding: chunked`: the chunked decoder must see the zero-size last chunk and the end
  of the trailer section, otherwise the page is incomplete.
* `Content-Length: n` (all values must be the same plain decimal number): at least `n` bytes must
  have arrived, otherwise the page is incomplete; the body is exactly the first `n`.
* neither: the body runs to the end of the connection. Whether that end was a clean close is the
  transport's business: `finishRead` turns a broken connection into an error. -/
def finishBody (r : Response) (rest : ByteArray) : Except String Response :=
  let cl := r.header? "content-length"
  if (r.headerAll "content-length").any (fun v => !isDigits v || some v != cl) then
    .error "malformed response: invalid or conflicting Content-Length"
  else if r.status == 204 || r.status == 304 then
    if (cl.bind String.toNat?).any (· != 0) then
      .error s!"malformed response: status {r.status} with a non-zero Content-Length"
    else .ok { r with body := .empty }
  else if r.isChunked then
    match Chunked.decodeRestB rest with
    | some (b, _) => .ok { r with body := b }
    | none => .error "incomplete page: the chunked body ended before its last chunk (or is malformed)"
  else
    match cl.bind String.toNat? with
    | some n =>
      if n ≤ rest.size then .ok { r with body := rest.extract 0 n }
      else .error s!"incomplete page: Content-Length is {n} bytes but only {rest.size} arrived"
    | none => .ok { r with body := rest }

/-- Parse a response; skips up to 8 interim (1xx) responses. -/
def parseResponseAux : Nat → ByteArray → Except String Response
  | 0, _ => .error "too many interim (1xx) responses"
  | fuel + 1, raw =>
    match parseHead raw with
    | .error e => .error e
    | .ok (r, rest) => if r.status / 100 == 1 then parseResponseAux fuel rest else finishBody r rest

def parseResponse (raw : ByteArray) : Except String Response := parseResponseAux 8 raw

/-- The body runs until the connection closes (no length, not chunked, may have a body). -/
def Response.closeDelimited (r : Response) : Bool :=
  !(r.status == 204 || r.status == 304) && !r.isChunked &&
    ((r.header? "content-length").bind String.toNat?).isNone

/-- The final (non-1xx) head and the bytes after it. -/
def finalHead : Nat → ByteArray → Option (Response × ByteArray)
  | 0, _ => none
  | fuel + 1, raw =>
    match parseHead raw with
    | .error _ => none
    | .ok (r, rest) => if r.status / 100 == 1 then finalHead fuel rest else some (r, rest)

def endsWithBlankLine (b : ByteArray) : Bool :=
  b.size ≥ 4 && b.extract (b.size - 4) b.size == "\r\n\r\n".toUTF8

/-- Has a full response arrived? Only decides when to stop reading; whether the page is accepted
is decided by `finishRead`/`parseResponse` (the theorems below). A complete chunked message with
nothing after it ends with CRLF CRLF, so the (linear-time) decoder runs only then: reading stays
linear per record instead of re-decoding the whole body each time. -/
def responseComplete (raw : ByteArray) : Bool :=
  match finalHead 8 raw with
  | none => false
  | some (r, rest) =>
    if r.closeDelimited then false
    else if r.isChunked && !(r.status == 204 || r.status == 304) && !endsWithBlankLine rest then false
    else (finishBody r rest).toOption.isSome

/-- The bytes read hold a complete response by its framing, whatever follows it (stray bytes
after a complete chunked body included). Unlike `responseComplete` this decodes the whole body,
so the read loop asks it only once, when a read fails. -/
def messageComplete (raw : ByteArray) : Bool :=
  match finalHead 8 raw with
  | none => false
  | some (r, rest) => !r.closeDelimited && (finishBody r rest).toOption.isSome

/-! ## What is proved about response framing -/

theorem finishBody_headers {r r' : Response} {rest : ByteArray} (h : finishBody r rest = .ok r') :
    r'.headers = r.headers ∧ r'.status = r.status := by
  unfold finishBody at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · cases h; exact ⟨rfl, rfl⟩
    · split at h
      · split at h
        · cases h; exact ⟨rfl, rfl⟩
        · cases h
      · split at h
        · split at h
          · cases h; exact ⟨rfl, rfl⟩
          · cases h
        · cases h; exact ⟨rfl, rfl⟩

theorem extract_suffix (raw : ByteArray) (j : Nat) :
    (raw.extract j raw.size).data.toList <:+ raw.data.toList := by
  rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
    List.take_of_length_le (by simp)]
  exact List.drop_suffix _ _

theorem parseResponseAux_finish : ∀ (fuel : Nat) (raw : ByteArray) (r : Response),
    parseResponseAux fuel raw = .ok r →
    ∃ r0 rest, rest.data.toList <:+ raw.data.toList ∧ finishBody r0 rest = .ok r
  | 0, _, _, h => by simp [parseResponseAux] at h
  | fuel + 1, raw, r, h => by
    simp only [parseResponseAux] at h
    split at h
    · cases h
    · rename_i r0 rest hp
      have hsuf : rest.data.toList <:+ raw.data.toList := by
        unfold parseHead at hp
        split at hp
        · cases hp
        · dsimp only at hp
          split at hp
          · cases hp
          · split at hp
            · cases hp
            · simp only [Except.ok.injEq, Prod.mk.injEq] at hp
              obtain ⟨-, rfl⟩ := hp
              exact extract_suffix raw _
      split at h
      · obtain ⟨r1, rest1, hs1, hf⟩ := parseResponseAux_finish fuel rest r h
        exact ⟨r1, rest1, hs1.trans hsuf, hf⟩
      · exact ⟨r0, rest, hsuf, h⟩

/-- **Content-Length is enforced** (RFC 9112 §6.3): if a response without Transfer-Encoding is
accepted and its Content-Length is `n`, its body has exactly `n` bytes. In particular a 19-byte
body declared as `Content-Length: 1000` is an error ("incomplete page"), not a short page. -/
theorem parseResponse_content_length (raw : ByteArray) (r : Response) (n : Nat)
    (h : parseResponse raw = .ok r)
    (hcl : (r.header? "content-length").bind String.toNat? = some n)
    (hte : r.header? "transfer-encoding" = none) : r.body.size = n := by
  obtain ⟨r0, rest, -, hf⟩ := parseResponseAux_finish 8 raw r h
  have ⟨hh, _⟩ := finishBody_headers hf
  have hdr : ∀ k, r.header? k = r0.header? k := fun k => by simp [Response.header?, hh]
  rw [hdr] at hcl hte
  unfold finishBody at hf
  dsimp only at hf
  split at hf
  · cases hf
  · split at hf
    · rename_i _ hz
      split at hf
      · cases hf
      · rename_i hnz
        cases hf
        rw [hcl] at hnz
        simp at hnz
        simp [hnz]
    · split at hf
      · simp [Response.isChunked, hte] at *
      · split at hf
        · rename_i m hm
          rw [hcl] at hm
          cases hm
          split at hf
          · rename_i hle
            cases hf
            simp only [ByteArray.size_extract]
            omega
          · cases hf
        · rename_i hm
          rw [hcl] at hm
          cases hm

/-- **A chunked body is accepted only when complete.** If an accepted response (other than 204/304)
is chunked, its body is what `Chunked.decodeRest` decodes from bytes of the response; by
`Chunked.decodeRest_truncated`, those bytes cut before the last chunk, the trailer section and the
final CRLF would have been rejected. -/
theorem parseResponse_chunked (raw : ByteArray) (r : Response)
    (h : parseResponse raw = .ok r) (hc : r.isChunked = true)
    (hs : r.status ≠ 204 ∧ r.status ≠ 304) :
    ∃ wire left, wire <:+ raw.data.toList ∧ Chunked.decodeRest wire = some (r.body.data.toList, left) := by
  obtain ⟨r0, rest, hsuf, hf⟩ := parseResponseAux_finish 8 raw r h
  have ⟨hh, hst⟩ := finishBody_headers hf
  have hc0 : r0.isChunked = true := by
    simpa [Response.isChunked, Response.header?, hh] using hc
  rw [hst] at hs
  unfold finishBody at hf
  dsimp only at hf
  split at hf
  · cases hf
  · split at hf
    · rename_i h204
      simp only [Bool.or_eq_true, beq_iff_eq] at h204
      omega
    · split at hf
      · rename_i b left hd
        cases hf
        refine ⟨rest.data.toList, rest.data.toList.drop left, hsuf, ?_⟩
        rw [← Chunked.decodeRestB_eq, hd]
        rfl
      · cases hf

/-- **Bounded body.** The body `finishBody` accepts is never larger than the bytes after the
head: a `Content-Length` body is a prefix of them, a chunked body is decoded in a `ByteArray`
(`Chunked.decodeRestB`, equal to `Chunked.decodeRest` by `Chunked.decodeRestB_eq`) and is at
most as long as its encoding (`Chunked.decodeRestB_size`). So no chunk size, however large, makes
lbrowse allocate more than the bytes it read, which `readLoopStep` stops collecting once they
pass `maxResponseSize` (`readLoopStep_size`). -/
theorem finishBody_size {r r' : Response} {rest : ByteArray} (h : finishBody r rest = .ok r') :
    r'.body.size ≤ rest.size := by
  unfold finishBody at h
  dsimp only at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h
      · cases h; simp
    · split at h
      · split at h
        · rename_i b j hd
          cases h
          exact Chunked.decodeRestB_size rest b j hd
        · cases h
      · split at h
        · split at h
          · cases h; simp only [ByteArray.size_extract]; omega
          · cases h
        · cases h; exact Nat.le_refl _

/-- How a read loop ended. -/
inductive ReadEnd where
  /-- the framing says the response is complete -/
  | complete
  /-- the peer closed cleanly: TLS close_notify, or TCP EOF for plain http -/
  | closed
  /-- a read failed (for TLS: TCP EOF without close_notify, a bad record, an alert, ...) or the
  response grew past `maxResponseSize` -/
  | broken (reason : String)
  deriving DecidableEq

/-- The page, given everything read and how reading ended. A broken connection is **never** a
page: whatever arrived is reported as incomplete. -/
def finishRead (raw : ByteArray) : ReadEnd → Except String Response
  | .broken e => .error s!"incomplete page: the connection broke before the response was complete ({e})"
  | _ => parseResponse raw

/-- **A read error is never shown as a complete page.** -/
theorem finishRead_broken (raw : ByteArray) (e : String) (r : Response) :
    finishRead raw (.broken e) ≠ .ok r := by
  simp [finishRead]

/-- A page is accepted only if `parseResponse` accepts all the bytes read (so the theorems above
apply) and the connection was not broken. -/
theorem finishRead_ok (raw : ByteArray) (e : ReadEnd) (r : Response) (h : finishRead raw e = .ok r) :
    parseResponse raw = .ok r ∧ ∀ msg, e ≠ .broken msg := by
  cases e with
  | broken m => simp [finishRead] at h
  | complete => exact ⟨h, by simp⟩
  | closed => exact ⟨h, by simp⟩

/-! ## The read loop: when a missing close_notify is a truncation

Many servers (Google, for example) close TCP without TLS close_notify right after a complete
response. RFC 8446 §6.1 and RFC 9112 §9.8 leave it to the application whether that is a
truncation. The rule here, for every byte stream:

* Reading stops as soon as the bytes read are a complete response **by their own framing**
  (`responseComplete`: `Content-Length` bytes arrived, or the chunked last chunk and the end of the
  trailer section arrived, or 204/304). Whatever the transport does afterwards (close_notify, a
  TCP EOF without it, a bad record, an alert) is never read, so it cannot change the page
  (`readLoopStep_complete`), and that page is shown (`responseComplete_accepted`,
  `framing_complete_shown`).
* A broken read (TLS: TCP EOF without close_notify, bad record, alert, ...) ends the page as
  complete if the bytes read already hold a complete response by its framing, even with stray
  bytes after it (`messageComplete`, `readLoopStep_failed_complete`); otherwise it is reported
  (`readLoopStep_broken_incomplete`) and never shown as a page (`finishRead_broken`): that is a
  truncation.
* A close-delimited body (no `Content-Length`, not chunked, not 204/304) is never complete by
  framing (`closeDelimited_not_complete`), so it is shown only after a clean end: TLS
  close_notify, or TCP EOF for plain http. Over TLS, an EOF without close_notify is a truncation.

`tlsReadResponse` and `recvAll` are this step function in a loop (IO, not verified). -/

/-- What one read of the transport gave. -/
inductive ReadResult where
  /-- application bytes -/
  | data (d : ByteArray)
  /-- a clean end: TLS close_notify (`Conn.read` returns `none`), or TCP EOF for plain http -/
  | closed
  /-- the read threw: TLS EOF without close_notify, a bad record, an alert, a socket error -/
  | failed (reason : String)

/-- One step of the read loop: everything read so far, and `some e` when reading stops. -/
def readLoopStep (acc : ByteArray) : ReadResult → ByteArray × Option ReadEnd
  | .data d =>
    let acc := acc ++ d
    if responseComplete acc then (acc, some .complete)
    else if acc.size > maxResponseSize then (acc, some (.broken "response too large"))
    else (acc, none)
  | .closed => (acc, some .closed)
  | .failed e => if messageComplete acc then (acc, some .complete) else (acc, some (.broken e))

/-- `finalHead` and `parseResponseAux` skip the same interim responses. -/
theorem parseResponseAux_finalHead : ∀ (fuel : Nat) (raw : ByteArray) (r : Response) (rest : ByteArray),
    finalHead fuel raw = some (r, rest) → parseResponseAux fuel raw = finishBody r rest
  | 0, _, _, _, h => by simp [finalHead] at h
  | fuel + 1, raw, r, rest, h => by
    simp only [finalHead] at h
    simp only [parseResponseAux]
    split at h
    · cases h
    · rename_i r0 rest0 hp
      split at h
      · rename_i h1
        simp only [h1, ↓reduceIte]
        exact parseResponseAux_finalHead fuel rest0 r rest h
      · rename_i h1
        simp only [h1]
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rfl

/-- **A response that is complete by its framing is accepted**: `parseResponse` returns a page
for it. -/
theorem responseComplete_accepted (raw : ByteArray) (h : responseComplete raw = true) :
    ∃ r, finishRead raw .complete = .ok r := by
  unfold responseComplete at h
  split at h
  · cases h
  · rename_i r rest hf
    have hp := parseResponseAux_finalHead 8 raw r rest hf
    split at h
    · cases h
    · split at h
      · cases h
      · cases hb : finishBody r rest with
        | error e => simp [hb, Except.toOption] at h
        | ok r' => exact ⟨r', by simp [finishRead, parseResponse, hp, hb]⟩

/-- **Once the framing says the response is complete, reading stops**: the transport is not read
again, so a later close_notify, TCP EOF without close_notify or error cannot change the result. -/
theorem readLoopStep_complete (acc d : ByteArray) (h : responseComplete (acc ++ d) = true) :
    readLoopStep acc (.data d) = (acc ++ d, some .complete) := by
  simp [readLoopStep, h]

/-- **A response complete by framing is shown, whatever the transport does next** (in particular
when the server then closes TCP without close_notify). -/
theorem framing_complete_shown (acc d : ByteArray) (h : responseComplete (acc ++ d) = true) :
    ∃ r, readLoopStep acc (.data d) = (acc ++ d, some .complete) ∧
      finishRead (acc ++ d) .complete = .ok r := by
  obtain ⟨r, hr⟩ := responseComplete_accepted _ h
  exact ⟨r, readLoopStep_complete acc d h, hr⟩

/-- The loop goes on only while the framing does not say the response is complete. -/
theorem readLoopStep_continue (acc raw : ByteArray) (ev : ReadResult)
    (h : readLoopStep acc ev = (raw, none)) : responseComplete raw = false := by
  cases ev with
  | data d =>
    simp only [readLoopStep] at h
    split at h
    · cases h
    · rename_i hc
      split at h
      · cases h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simpa using hc
  | closed => simp [readLoopStep] at h
  | failed e =>
    simp only [readLoopStep] at h
    split at h <;> simp at h

/-- **Reading stops at `maxResponseSize`**: while the loop goes on reading, the bytes held are at
most `maxResponseSize` (32 MiB); the read that crosses it ends the loop. -/
theorem readLoopStep_size (acc raw : ByteArray) (ev : ReadResult)
    (h : readLoopStep acc ev = (raw, none)) : raw.size ≤ maxResponseSize := by
  cases ev with
  | data d =>
    simp only [readLoopStep] at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hs
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        omega
  | closed => simp [readLoopStep] at h
  | failed e =>
    simp only [readLoopStep] at h
    split at h <;> simp at h

/-- **A truncation is reported only before the framing says the response is complete**: if the
bytes read so far are not a complete response and a step ends the loop as broken, the bytes are
still not a complete response (and by `finishRead_broken` no page is shown). -/
theorem readLoopStep_broken_incomplete (acc raw : ByteArray) (ev : ReadResult) (m : String)
    (hacc : responseComplete acc = false) (h : readLoopStep acc ev = (raw, some (.broken m))) :
    responseComplete raw = false := by
  cases ev with
  | data d =>
    simp only [readLoopStep] at h
    split at h
    · simp at h
    · rename_i hc
      split at h
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, -⟩ := h
        simpa using hc
      · simp at h
  | closed => simp [readLoopStep] at h
  | failed e =>
    simp only [readLoopStep] at h
    split at h
    · simp at h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact hacc

theorem messageComplete_accepted (raw : ByteArray) (h : messageComplete raw = true) :
    ∃ r, finishRead raw .complete = .ok r := by
  unfold messageComplete at h
  split at h
  · cases h
  · rename_i r rest hf
    have hp := parseResponseAux_finalHead 8 raw r rest hf
    simp only [Bool.and_eq_true] at h
    cases hb : finishBody r rest with
    | error e => simp [hb, Except.toOption] at h
    | ok r' => exact ⟨r', by simp [finishRead, parseResponse, hp, hb]⟩

/-- **A failed read after a complete message is not a truncation** (the reviewer's case: a
complete chunked response, then stray bytes, then TCP EOF without close_notify). If the bytes
read hold a complete response by its framing, a failed read ends the loop as complete and that
response is shown; otherwise it is a broken read and no page is shown (`finishRead_broken`). -/
theorem readLoopStep_failed_complete (acc : ByteArray) (e : String) :
    (messageComplete acc = true →
      readLoopStep acc (.failed e) = (acc, some .complete) ∧ ∃ r, finishRead acc .complete = .ok r) ∧
    (messageComplete acc = false → readLoopStep acc (.failed e) = (acc, some (.broken e))) :=
  ⟨fun h => ⟨by simp [readLoopStep, h], messageComplete_accepted acc h⟩,
   fun h => by simp [readLoopStep, h]⟩

/-- How a TLS read result is seen by the read loop: data, a clean end (`none` from `Conn.read`
after close_notify), or a failure (anything `Conn.read` threw: LeanTLS's `truncationError` for a
TCP EOF without close_notify, a bad record, an alert). Used by `tlsReadResponse`. -/
def readResultOf : Except String (Option ByteArray) → ReadResult
  | .ok (some d) => .data d
  | .ok none => .closed
  | .error e => .failed e

/-- **A TLS read error is never a clean end**: every error `Conn.read` throws (the truncation
error included) becomes `.failed`, which `readLoopStep` turns into a broken read unless the bytes
already hold a complete response; only `none` (close_notify) is `.closed`. -/
theorem readResultOf_error (e : String) : readResultOf (.error e) = .failed e := rfl

theorem readResultOf_closed (r : Except String (Option ByteArray)) :
    readResultOf r = .closed ↔ r = .ok none := by
  cases r with
  | error e => simp [readResultOf]
  | ok o => cases o <;> simp [readResultOf]

/-- **A close-delimited body is never complete by framing**: it is shown only after a clean end
(`ReadEnd.closed`: TLS close_notify, or TCP EOF for plain http). -/
theorem closeDelimited_not_complete (raw : ByteArray) (r : Response) (rest : ByteArray)
    (h : finalHead 8 raw = some (r, rest)) (hc : r.closeDelimited = true) :
    responseComplete raw = false := by
  simp [responseComplete, h, hc]

/-- What we know about the transport of a fetched page. -/
structure Transport where
  tls : Bool
  certCount : Nat := 0
  verified : Bool := false
  group : String := ""
  /-- Cipher suite name (`TLS13.suiteName`). -/
  cipher : String := ""
  /-- Leaf certificate subject names, when verified. -/
  names : List String := []

/-- How to make TLS connections: roots to trust, or `insecure` to skip certificate checks. -/
structure TlsConfig where
  trust : Option LeanTLS.TrustStore := none
  insecure : Bool := false

/-- Plain http: read until the response is complete by framing, or TCP EOF (a clean end for
plain http), or an error. `readLoopStep` decides. -/
partial def recvAll (sock : Std.Async.TCP.Socket.Client) (acc : ByteArray := .empty) :
    IO (ByteArray × ReadEnd) := do
  let ev ← try
      match ← (sock.recv? 65536).block with
      | some d => pure (if d.size == 0 then ReadResult.closed else .data d)
      | none => pure .closed
    catch e => pure (.failed (toString e))
  match readLoopStep acc ev with
  | (acc, some e) => return (acc, e)
  | (acc, none) => recvAll sock acc

/-- TLS: read until the response is complete by framing (the rest of the stream is then not
read, `readLoopStep_complete`), or `c.read` returns `none` (close_notify), or `c.read` throws
(including LeanTLS's `truncationError` for a TCP EOF without close_notify), which is a broken
read: `finishRead` reports the page as incomplete. -/
partial def tlsReadResponse (c : LeanTLS.Conn) (acc : ByteArray := .empty) :
    IO (ByteArray × ReadEnd) := do
  let ev ← try
      pure (readResultOf (.ok (← c.read)))
    catch e => pure (readResultOf (.error (toString e)))
  match readLoopStep acc ev with
  | (acc, some e) => return (acc, e)
  | (acc, none) => tlsReadResponse c acc

/-- The request head. Path and host are sanitized (`requestTarget_no_crlf`, `cleanHost_no_crlf`),
so nothing from a URL can add a header line. -/
def requestHead (u : Url) : String :=
  let port := if u.port == Url.defaultPort u.scheme then "" else s!":{u.port}"
  s!"GET {requestTarget u} HTTP/1.1\r\nHost: {cleanHost u.host}{port}\r\n\
     User-Agent: LeanBrowse/0.1 (LeanTLS)\r\n\
     Accept: text/html,text/plain;q=0.9,*/*;q=0.5\r\nAccept-Encoding: identity\r\n\
     Connection: close\r\n\r\n"

def requestBytes (u : Url) : ByteArray := (requestHead u).toUTF8

def fetchOnce (cfg : TlsConfig) (u : Url) : IO (Response × Transport) := do
  if u.host.isEmpty || !(u.host.all hostChar) then
    throw <| IO.userError s!"invalid host name: {u.host}"
  let port := u.port.toUInt16
  if u.port == 0 || u.port > 65535 then throw <| IO.userError s!"invalid port: {u.port}"
  if u.scheme == "https" then
    let c ← LeanTLS.connect u.host port cfg.trust cfg.insecure
    c.write (requestBytes u)
    let (raw, e) ← tlsReadResponse c
    c.close
    match finishRead raw e with
    | .ok r => return (r, { tls := true, certCount := c.peerCerts.length, verified := c.verified,
                            group := c.group, cipher := LeanTLS.TLS13.suiteName c.cipherSuite,
                            names := (c.leaf.map (·.dnsNames)).getD [] })
    | .error e => throw <| IO.userError e
  else
    let sock ← LeanTLS.tcpConnect u.host port
    (sock.send (requestBytes u)).block
    let (raw, e) ← recvAll sock
    match finishRead raw e with
    | .ok r => return (r, { tls := false })
    | .error e => throw <| IO.userError e

/-! ## Redirects -/

/-- What to do after a response. -/
inductive Next where
  | done
  | follow (u : Url)
  | refuse (reason : String)
  deriving DecidableEq

def isRedirect (status : Nat) : Bool := status ∈ [301, 302, 303, 307, 308]

/-- Follow a redirect, except from https to anything else (a downgrade to plain http): refused. -/
def nextHop (cur : Url) (r : Response) : Next :=
  if !isRedirect r.status then .done else
  match (r.header? "location").bind (resolve cur) with
  | none => .done
  | some u' =>
    if cur.scheme == "https" && u'.scheme != "https" then
      .refuse s!"refused redirect from https to {u'} (it would drop encryption); open it with g if you mean to"
    else .follow u'

/-- **No silent downgrade**: a redirect is followed from an https page only to an https URL. -/
theorem nextHop_no_downgrade (cur u' : Url) (r : Response) (h : nextHop cur r = .follow u')
    (hs : cur.scheme = "https") : u'.scheme = "https" := by
  unfold nextHop at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · rename_i v _ hd
        cases h
        simpa [hs] using hd

/-- GET, following at most `budget - 1` redirects. Structural recursion on `budget`: at most
`budget` requests are made. -/
def fetchLoop (cfg : TlsConfig) : Nat → Url → IO (Url × Response × Transport)
  | 0, _ => throw <| IO.userError "too many redirects"
  | budget + 1, u => do
    let (r, t) ← fetchOnce cfg u
    match nextHop u r with
    | .done => return (u, r, t)
    | .follow u' => fetchLoop cfg budget u'
    | .refuse msg => throw <| IO.userError msg

/-- GET with up to `maxRedirects` redirects (9 requests at most by default). Returns the final URL. -/
def fetch (cfg : TlsConfig) (u : Url) (maxRedirects : Nat := 8) : IO (Url × Response × Transport) :=
  fetchLoop cfg (maxRedirects + 1) u

end LeanBrowse
