import LeanTLS.X509
/-!
# The macOS system roots

macOS keeps the root certificates it trusts in the keychain `SystemRootCertificates` and, apart
from them, *trust settings*: which of these roots count, and what the administrator or the user
decided about a root ("Never Trust" in Keychain Access). `/etc/ssl/cert.pem` is a separate, older
list that comes with the command-line tools and knows nothing of the settings.

`systemRoots` asks Apple's `/usr/bin/security` for both (no other keychain is read, so a
certificate that merely lies in the login or System keychain is never a root) and keeps a root
only if (`usable`)
* the system trust settings list it, with no refusal and no restriction to some uses, and
* neither the administrator's nor the user's trust settings refuse it, for any use.

Whatever cannot be read or understood is an error, never a root. Not looked at: roots that an
administrator or user added (`SSL_CERT_FILE` is the way to use those), and the limits Apple keeps
outside the trust settings (purposes of Apple's own roots, revocation lists).
-/
namespace LeanTLS.Keychain

/-- Trust settings: per SHA-1 fingerprint (upper-case hex) the `(key, value)` pairs of its entry.
The value is the property-list text that follows the key. -/
abbrev Settings := List (String × List (String × String))

/-! ## Which roots count -/

/-- The entry says only "trusted", with no result, use or other condition attached. -/
def unrestricted (fields : List (String × String)) : Bool :=
  !fields.any fun f => f.1.startsWith "kSecTrustSettings"

/-- The value is the result `kSecTrustSettingsResultTrustRoot` (1) or `...TrustAsRoot` (2). -/
def trustResult (value : String) : Bool :=
  let v := value.trimAscii.toString
  v.startsWith "<integer>1</integer>" || v.startsWith "<integer>2</integer>"

/-- Some result in the entry is not a trust result (3 is "deny", 4 "unspecified"). -/
def refuses (fields : List (String × String)) : Bool :=
  fields.any fun f => f.1 == "kSecTrustSettingsResult" && !trustResult f.2

/-- `system` lists the root, every time without restriction, and no domain in `others` (the
administrator's and the user's settings) refuses it. -/
def accepted (system : Settings) (others : List Settings) (sha1 : String) : Bool :=
  system.any (·.1 == sha1) && system.all (fun e => e.1 != sha1 || unrestricted e.2) &&
    others.all fun s => s.all fun e => e.1 != sha1 || !refuses e.2

/-- The DER certificates among `certs` (fingerprint, DER) that are accepted as roots. -/
def usable (system : Settings) (others : List Settings) (certs : List (String × ByteArray)) :
    List ByteArray :=
  (certs.filter fun c => accepted system others c.1).map (·.2)

/-- **Only certificates from the keychain that the system's settings list are roots, and none
that the administrator's or the user's settings refuse.** -/
theorem mem_usable {system : Settings} {others : List Settings} {certs : List (String × ByteArray)}
    {der : ByteArray} (h : der ∈ usable system others certs) :
    ∃ sha1, (sha1, der) ∈ certs ∧ (∃ fields, (sha1, fields) ∈ system) ∧
      (∀ fields, (sha1, fields) ∈ system → unrestricted fields = true) ∧
      ∀ s ∈ others, ∀ fields, (sha1, fields) ∈ s → refuses fields = false := by
  simp only [usable, List.mem_map, List.mem_filter] at h
  obtain ⟨⟨sha1, d⟩, ⟨hmem, hacc⟩, rfl⟩ := h
  simp only [accepted, Bool.and_eq_true, List.any_eq_true, List.all_eq_true, beq_iff_eq,
    Bool.or_eq_true, bne_iff_ne, ne_eq, Bool.not_eq_true'] at hacc
  obtain ⟨⟨⟨e, he, hsha⟩, hsys⟩, hoth⟩ := hacc
  refine ⟨sha1, hmem, ⟨e.2, by rw [← hsha]; exact he⟩, fun f hf => ?_, fun s hs f hf => ?_⟩
  · exact (hsys _ hf).resolve_left (· rfl)
  · exact (hoth s hs _ hf).resolve_left (· rfl)

/-! ## Reading what `security` prints -/

/-- A SHA-1 fingerprint as `security` writes it: 40 upper-case hexadecimal digits. -/
def isSha1 (s : String) : Bool :=
  s.length == 40 && s.all fun c => c.isDigit || ('A' ≤ c && c ≤ 'F')

/-- The output of `security find-certificate -a -Z -p`: before each certificate in PEM form a line
`SHA-1 hash: <hex>`. Every such line must be followed by exactly one certificate. -/
def parseCerts (out : String) : Except String (List (String × ByteArray)) :=
  match out.splitOn "SHA-1 hash: " with
  | [] => .ok []
  | first :: rest => do
    unless (← X509.pemCertsE first).isEmpty do throw "a certificate without its SHA-1 hash"
    rest.mapM fun part => do
      let sha1 := ((part.splitOn "\n").headD "").trimAscii.toString
      unless isSha1 sha1 do throw "unexpected SHA-1 hash"
      match ← X509.pemCertsE part with
      | [der] => return (sha1, der)
      | _ => throw "expected one certificate after each SHA-1 hash"

/-- The property list `security trust-settings-export` writes: in the dictionary `trustList` one
entry per root, with its SHA-1 fingerprint as the key. Keys up to the next fingerprint belong to
the entry. -/
def parseSettings (plist : String) : Except String Settings := do
  let parts := (plist.splitOn "<key>").drop 1
  let mut found := false
  let mut entries : Settings := []
  for part in parts do
    match part.splitOn "</key>" with
    | [key, value] =>
      if key == "trustList" then found := true
      else if isSha1 key then entries := (key, []) :: entries
      else match entries with
        | (sha1, fields) :: rest => entries := (sha1, (key, value) :: fields) :: rest
        | [] => pure ()
    | _ => throw "malformed property list"
  unless found do throw "no trustList"
  return entries

/-! ## Asking macOS -/

/-- Apple's roots. This file is part of the sealed system volume. -/
def rootsPath : System.FilePath := "/System/Library/Keychains/SystemRootCertificates.keychain"

/-- Run Apple's `security` (by its full path, without a shell) and return what it prints. -/
def security (args : Array String) : IO String := do
  let out ← IO.Process.output { cmd := "/usr/bin/security", args, stdin := .null }
  unless out.exitCode == 0 do
    throw <| IO.userError s!"security {args.getD 0 ""} failed: {out.stderr.trimAscii.toString}"
  return out.stdout

/-- The trust settings of one domain: `-s` system, `-d` administrator, none: the user. The tool
writes them only to a file, so they pass through a private temporary directory. -/
def settings (domain : Array String) : IO Settings :=
  IO.FS.withTempDir fun dir => do
    let file := dir / "trust.plist"
    discard <| security (#["trust-settings-export"] ++ domain ++ #[file.toString])
    match parseSettings (← IO.FS.readFile file) with
    | .ok s => return s
    | .error e => throw <| IO.userError s!"trust settings: {e}"

/-- The roots macOS trusts, as DER certificates. -/
def systemRoots : IO (List ByteArray) := do
  let certs ← match parseCerts (← security #["find-certificate", "-a", "-Z", "-p", rootsPath.toString]) with
    | .ok cs => pure cs
    | .error e => throw <| IO.userError s!"{rootsPath}: {e}"
  let system ← settings #["-s"]
  let admin ← settings #["-d"]
  let user ← settings #[]
  return usable system [admin, user] certs

end LeanTLS.Keychain
