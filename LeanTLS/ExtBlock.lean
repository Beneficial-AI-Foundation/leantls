import LeanTLS.Messages
/-!
# Extension blocks as entry lists (RFC 8446 §4.2) and the CertificateRequest (§4.3.2)

An extension block is split into its entries `(extension_type, extension_data)` by one generic
parser (`extEntries`); what each side does with the entries is then a pure function of that
list. This is what makes "ignore unrecognized extensions" a theorem: the functions below never
read the data of an extension type they do not act on (`crExtCheck_congr` here,
`applyCHExts_congr` for the ClientHello in `ServerMessages`).

The client's answer to a CertificateRequest (it has no certificate, so it sends an empty
Certificate and then Finished) is in `Client.lean` (`authStep`, `clientFinalFlight`).
-/
namespace LeanTLS.TLS13
open Parser

/-- Parse items until the (sub-)buffer is exhausted. -/
def many (p : Parser α) : Nat → Parser (List α)
  | 0 => pure []
  | fuel + 1 => fun b i =>
    if i ≥ b.size then .ok ([], i) else
    (do let x ← p; let xs ← many p fuel; pure (x :: xs)) b i

/-- `T items<..2^16-1>`: a 2-byte length, then items filling exactly that many bytes. -/
def vecOf16 (p : Parser α) : Parser (List α) := do
  let len ← n16
  sub len (many p len)

/-- One extension: `extension_type(2) ‖ extension_data<0..2^16-1>` (§4.2). -/
def extEntry : Parser (Nat × ByteArray) := do
  let ty ← n16
  let l ← n16
  let d ← bytes l
  pure (ty, d)

/-- The entries of an extension block of `n` bytes (the block without its 2-byte length), in
the order received, duplicates kept. -/
def extEntries (n : Nat) : Parser (List (Nat × ByteArray)) := many extEntry n

/-- The extension types RFC 8446 §4.2 defines (the table there): server_name (0),
max_fragment_length (1), status_request (5), supported_groups (10), signature_algorithms (13),
use_srtp (14), heartbeat (15), ALPN (16), signed_certificate_timestamp (18),
client_certificate_type (19), server_certificate_type (20), padding (21), pre_shared_key (41),
early_data (42), supported_versions (43), cookie (44), psk_key_exchange_modes (45),
certificate_authorities (47), oid_filters (48), post_handshake_auth (49),
signature_algorithms_cert (50), key_share (51). These are the types LeanTLS "recognizes" in the
sense of §4.2; every other type is unrecognized. -/
def rfc8446Exts : List Nat :=
  [0, 1, 5, 10, 13, 14, 15, 16, 18, 19, 20, 21, 41, 42, 43, 44, 45, 47, 48, 49, 50, 51]

/-- The types the §4.2 table allows in a CertificateRequest ("CR"): status_request,
signature_algorithms, signed_certificate_timestamp, certificate_authorities, oid_filters,
signature_algorithms_cert. -/
def crAllowed : List Nat := [5, 13, 18, 47, 48, 50]

/-- `SignatureSchemeList` (§4.2.3): `SignatureScheme supported_signature_algorithms<2..2^16-2>`,
consuming the extension data exactly; `none` when malformed or empty. -/
def parseSchemeList (d : ByteArray) : Option (List Nat) :=
  match Parser.run (vecOf16 n16) d with
  | .ok l => if l.isEmpty then none else some l
  | .error _ => none

/-- CertificateRequest body (RFC 9846 §4.4.1): `opaque certificate_request_context<0..2^8-1>;
Extension extensions<0..2^16-1>;` → `(context, entries)`. (RFC 8446 wrote `<2..2^16-1>`; 9846
corrects the lower bound to 0: an empty block is syntactically valid and then refused by
`crExtCheck` for the missing signature_algorithms, `missing_extension`.) -/
def parseCertificateRequest : Parser (ByteArray × List (Nat × ByteArray)) := do
  let cl ← n8
  let ctx ← bytes cl
  let el ← n16
  let es ← sub el (extEntries el)
  pure (ctx, es)

/-- §4.2, §4.3.2: the client's check of a CertificateRequest's extensions, in this order:
no type twice → `illegal_parameter` (47); a type RFC 8446 defines (`rfc8446Exts`) that the
table does not allow in a CertificateRequest → `illegal_parameter` (47); no
signature_algorithms → `missing_extension` (109); a malformed signature_algorithms or
signature_algorithms_cert list → `decode_error` (50). Every other extension (unrecognized ones
included) is ignored: only the types are looked at, and only the data of types 13 and 50. -/
def crExtCheck (es : List (Nat × ByteArray)) : Option Nat :=
  let types := es.map (·.1)
  if !decide types.Nodup then some 47
  else if types.any (fun t => rfc8446Exts.contains t && !crAllowed.contains t) then some 47
  else if !types.contains 13 then some 109
  else if es.any (fun e => (e.1 == 13 || e.1 == 50) && (parseSchemeList e.2).isNone) then some 50
  else none

/-- §4.3.2: a CertificateRequest received in the handshake. Malformed → `decode_error` (50);
then `crExtCheck`. Returns the `certificate_request_context`, which the client echoes in its
Certificate (§4.4.2). -/
def checkCertificateRequest (body : ByteArray) : Except Nat ByteArray :=
  match Parser.run parseCertificateRequest body with
  | .error _ => .error 50
  | .ok (ctx, es) =>
    match crExtCheck es with
    | some a => .error a
    | none => .ok ctx

/-! ## Unrecognized extensions are ignored (non-interference) -/

/-- Two entry lists that agree on every type and on the data of every type in `keep`. -/
def SameExcept (keep : Nat → Prop) : List (Nat × ByteArray) → List (Nat × ByteArray) → Prop
  | [], [] => True
  | e :: es, e' :: es' => e.1 = e'.1 ∧ (keep e.1 → e.2 = e'.2) ∧ SameExcept keep es es'
  | _, _ => False

theorem SameExcept.types {keep : Nat → Prop} :
    ∀ {es es' : List (Nat × ByteArray)}, SameExcept keep es es' → es.map (·.1) = es'.map (·.1)
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h1, _, h3⟩ => by simp [h1, SameExcept.types h3]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem SameExcept.any {keep : Nat → Prop} (p : Nat × ByteArray → Bool)
    (hp : ∀ t d d', ¬ keep t → p (t, d) = p (t, d')) :
    ∀ {es es' : List (Nat × ByteArray)}, SameExcept keep es es' → es.any p = es'.any p
  | [], [], _ => rfl
  | (t, d) :: _, (t', d') :: _, ⟨h1, h2, h3⟩ => by
    simp only at h1 h2
    subst h1
    have ih := SameExcept.any p hp h3
    by_cases hk : keep t
    · simp [h2 hk, ih]
    · simp [hp t d d' hk, ih]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- **A CertificateRequest's verdict does not depend on the contents of any extension other
than signature_algorithms (13) and signature_algorithms_cert (50)**: in particular not on the
data of unrecognized extensions (§4.3.2 "Clients MUST ignore unrecognized extensions", §9.3). -/
theorem crExtCheck_congr (es es' : List (Nat × ByteArray))
    (h : SameExcept (fun t => t = 13 ∨ t = 50) es es') : crExtCheck es = crExtCheck es' := by
  have ht := h.types
  have ha := SameExcept.any (fun e => (e.1 == 13 || e.1 == 50) && (parseSchemeList e.2).isNone)
    (fun t d d' hk => by
      have : (t == 13 || t == 50) = false := by
        simp only [not_or] at hk; simp [hk.1, hk.2]
      simp [this]) h
  unfold crExtCheck
  simp only [ht, ha]

end LeanTLS.TLS13
