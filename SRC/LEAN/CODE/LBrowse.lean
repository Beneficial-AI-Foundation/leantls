import LeanBrowse
open LeanBrowse LeanBrowse.Term

/-! # lbrowse — a tiny terminal web browser on LeanTLS

All output goes through `Term.emit` / `Term.emitErr`, which print a `Term.Doc`: every string from
the network is sanitized on its way in (`LeanBrowse.screen_safe`). -/

def termWidth : IO Nat := do
  let w := (← IO.getEnv "COLUMNS").bind String.toNat?
  return min 110 ((w.getD 100) - 2)

def load (cfg : TlsConfig) (u : Url) : IO View := do
  let (u, r, t) ← fetch cfg u
  let page := pageOf ((r.header? "content-type").getD "text/html") r.body
  let w ← termWidth
  let lines := page.lines.toList.flatMap (Html.wrap w) |>.toArray
  return { url := u, page, lines, status := r.status, transport := t }

partial def loop (cfg : TlsConfig) (stdin : IO.FS.Stream) (hist : List View) (v : View) (pos : Nat) (pageLen : Nat) :
    IO Unit := do
  let more := pos < v.lines.size
  emit [seg .dim s!"[{min pos v.lines.size}/{v.lines.size} lines · {v.page.links.size} links{if more then " · Enter for more" else ""}] ",
        seg .plain "> "]
  let line ← stdin.getLine
  if line.isEmpty then return   -- EOF
  let cmd := line.trimAscii.toString
  let go (u? : Option Url) : IO Unit := do
    match u? with
    | none => emit (Term.line .plain "  (unsupported or invalid link)"); loop cfg stdin hist v pos pageLen
    | some u =>
      emit (Term.line .dim s!"  loading {u} …")
      try
        let v' ← load cfg u
        emit ([nl] ++ bannerDoc v' ++ linesDoc v' 0 pageLen)
        loop cfg stdin (v :: hist) v' pageLen pageLen
      catch e =>
        emit (errorDoc (toString e))
        loop cfg stdin hist v pos pageLen
  if cmd.isEmpty then
    if more then emit (linesDoc v pos pageLen); loop cfg stdin hist v (pos + pageLen) pageLen
    else loop cfg stdin hist v pos pageLen
  else if cmd == "q" then return
  else if cmd == "h" || cmd == "?" then emit (Term.line .plain helpText); loop cfg stdin hist v pos pageLen
  else if cmd == "t" then emit (linesDoc v 0 pageLen); loop cfg stdin hist v pageLen pageLen
  else if cmd == "l" then
    emit (linksDoc v false)
    loop cfg stdin hist v pos pageLen
  else if cmd == "b" then
    match hist with
    | p :: rest => emit (bannerDoc p ++ linesDoc p 0 pageLen); loop cfg stdin rest p pageLen pageLen
    | [] => emit (Term.line .plain "  (no history)"); loop cfg stdin hist v pos pageLen
  else if cmd == "r" then go (some v.url)
  else if cmd.startsWith "g " then go (parseUrl (cmd.drop 2).toString)
  else match cmd.toNat? with
    | some n =>
      match pickLink v.page.links n with
      | some h => go (resolve v.url h)
      | none => emit (Term.line .plain s!"  no link [{n}]"); loop cfg stdin hist v pos pageLen
    | none => go (parseUrl cmd)

def main (args : List String) : IO UInt32 := do
  let dump := args.contains "--dump"
  let insecure := args.contains "--insecure"
  let args := args.filter (fun a => a != "--dump" && a != "--insecure")
  let start := args.headD "https://example.com/"
  let some u := parseUrl start | emitErr (Term.line .plain s!"bad URL: {start}"); return 2
  try
    let trust ← if insecure then pure none else some <$> LeanTLS.TrustStore.load
    let cfg : TlsConfig := { trust, insecure }
    let v ← load cfg u
    if dump then
      emit (dumpDoc v)
      return 0
    emit (bannerDoc v ++ Term.line .dim helpText ++ linesDoc v 0 40)
    loop cfg (← IO.getStdin) [] v 40 40
    return 0
  catch e =>
    emitErr (Term.line .plain s!"lbrowse: {e}")
    return 1
