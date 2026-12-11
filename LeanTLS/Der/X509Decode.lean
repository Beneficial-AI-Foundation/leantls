import LeanTLS.Der.X509Spec
import LeanTLS.Der.Decode
/-!
# RFC 5280 certificate decoders (the code that runs)

Each decoder takes a DER `Value` (from `Der.decode`) and returns the ASN.1-level structure, or
`none`. `LeanTLS.Der.X509Props` proves each one accepts exactly the encodings of
`LeanTLS.Der.X509Spec` that satisfy its well-formedness conditions; nothing malformed is treated
as absent.
-/
namespace LeanTLS.Der

/-- `mapM` for `Option`, written out. -/
def mapO {α β : Type} (f : α → Option β) : List α → Option (List β)
  | [] => some []
  | x :: xs =>
    match f x with
    | none => none
    | some b => (mapO f xs).map (b :: ·)

/-- No element twice. -/
def noDup : List (List Nat) → Bool
  | [] => true
  | x :: xs => !xs.contains x && noDup xs

def decAlg : Value → Option AlgId
  | .cons 0x30 [o] => (asOid o).map fun oid => ⟨oid, none⟩
  | .cons 0x30 [o, p] => (asOid o).map fun oid => ⟨oid, some p⟩
  | _ => none

def decAtv : Value → Option Atv
  | .cons 0x30 [o, v] => (asOid o).map fun oid => (oid, v)
  | _ => none

def decRdn : Value → Option Rdn
  | .cons 0x31 (a :: as) => mapO decAtv (a :: as)
  | _ => none

def decName : Value → Option Name
  | .cons 0x30 rs => mapO decRdn rs
  | _ => none

def decValidity : Value → Option Validity
  | .cons 0x30 [a, b] =>
    match asTime a, asTime b with
    | some x, some y => some ⟨x, y⟩
    | _, _ => none
  | _ => none

def decSpki : Value → Option Spki
  | .cons 0x30 [a, k] =>
    match decAlg a, asBits k with
    | some x, some y => some ⟨x, y⟩
    | _, _ => none
  | _ => none

def decExt : Value → Option Ext
  | .cons 0x30 [o, v] =>
    match asOid o, asOct v with
    | some oid, some val => some ⟨oid, false, val⟩
    | _, _ => none
  | .cons 0x30 [o, c, v] =>
    match asOid o, asBool c, asOct v with
    | some oid, some true, some val => some ⟨oid, true, val⟩
    | _, _, _ => none
  | _ => none

/-- `[1]`/`[2] IMPLICIT BIT STRING`. -/
def decUid (tag : Nat) : Value → Option BitStr
  | .prim t (u :: bs) => if t = tag ∧ bitsOk u bs = true then some ⟨u, bs⟩ else none
  | _ => none

def decExts : Value → Option (List Ext)
  | .cons 0xa3 [.cons 0x30 (e :: es)] =>
    match mapO decExt (e :: es) with
    | some l => if noDup (l.map (·.oid)) then some l else none
    | none => none
  | _ => none

/-- The version field: absent (v1), or `[0] EXPLICIT` v2/v3 (DER omits the DEFAULT v1, so an
    explicit v1 is refused). -/
def decVersion : List Value → Option (Nat × List Value)
  | [] => some (0, [])
  | v :: r =>
    if v.tag = 0xa0 then
      match v with
      | .cons _ [x] =>
        match asNat x with
        | some n => if n = 1 ∨ n = 2 then some (n, r) else none
        | none => none
      | _ => none
    else some (0, v :: r)

/-- An optional field with identifier `tag`: present iff the next value has that tag. -/
def optF {α : Type} (tag : Nat) (dec : Value → Option α) : List Value → Option (Option α × List Value)
  | [] => some (none, [])
  | v :: r => if v.tag = tag then (dec v).map fun a => (some a, r) else some (none, v :: r)

def decTbs : Value → Option Tbs
  | .cons 0x30 items =>
    match decVersion items with
    | some (ver, serial :: alg :: iss :: val :: sub :: spki :: rest) =>
      match asInt serial, decAlg alg, decName iss, decValidity val, decName sub, decSpki spki with
      | some s, some a, some i, some vd, some sb, some sp =>
        match optF 0x81 (decUid 0x81) rest with
        | some (iu, rest1) =>
          match optF 0x82 (decUid 0x82) rest1 with
          | some (su, rest2) =>
            match optF 0xa3 decExts rest2 with
            | some (ex, []) =>
              if ((iu.isSome || su.isSome) → 1 ≤ ver) ∧ (ex.isSome → ver = 2) then
                some ⟨ver, s, a, i, vd, sb, sp, iu, su, ex⟩
              else none
            | _ => none
          | none => none
        | none => none
      | _, _, _, _, _, _ => none
    | _ => none
  | _ => none

def decCert : Value → Option Certificate
  | .cons 0x30 [t, a, s] =>
    match decTbs t, decAlg a, asBits s with
    | some tb, some al, some sg =>
      if (algV al).encode = (algV tb.sigAlg).encode then some ⟨tb, al, sg⟩ else none
    | _, _, _ => none
  | _ => none

/-- The certificate parser on octets: one DER value, decoded as a `Certificate`. -/
def parseCertificate (s : List Nat) : Option Certificate :=
  match decode s with
  | some v => decCert v
  | none => none

/-! ## Extension values -/

def decBC : Value → Option BCons
  | .cons 0x30 [] => some ⟨false, none⟩
  | .cons 0x30 [x] =>
    match asBool x with
    | some true => some ⟨true, none⟩
    | some false => none
    | none => (asNat x).map fun n => ⟨false, some n⟩
  | .cons 0x30 [x, y] =>
    match asBool x, asNat y with
    | some true, some n => some ⟨true, some n⟩
    | _, _ => none
  | _ => none

def decKU (v : Value) : Option BitStr :=
  match asBits v with
  | some b => if b.bytes ≠ [] ∧ (b.bytes.getLast?.getD 0) / 2 ^ b.unused % 2 = 1 then some b else none
  | none => none

def decEKU : Value → Option (List (List Nat))
  | .cons 0x30 (o :: os) => mapO asOid (o :: os)
  | _ => none

def decGName (v : Value) : Option GName :=
  match v with
  | .prim 0x82 s => if s.all (· < 128) then some (.dns s) else none
  | .prim 0x87 a => if a.length = 4 ∨ a.length = 16 then some (.ip a) else none
  | v => if v.tag ∈ otherGNTags then some (.other v) else none

def decSAN : Value → Option (List GName)
  | .cons 0x30 (g :: gs) => mapO decGName (g :: gs)
  | _ => none

def decNcBase : Value → Option GName
  | .prim 0x82 s => if s.all (· < 128) then some (.dns s) else none
  | .prim 0x87 a => if a.length = 8 ∨ a.length = 32 then some (.ip a) else none
  | _ => none

def decSubtree : Value → Option GName
  | .cons 0x30 [g] => decNcBase g
  | _ => none

def decSubtrees (tag : Nat) : Value → Option (List GName)
  | .cons t (x :: xs) => if t = tag then mapO decSubtree (x :: xs) else none
  | _ => none

def decNC : Value → Option NCons
  | .cons 0x30 items =>
    match optF 0xa0 (decSubtrees 0xa0) items with
    | some (p, r) =>
      match optF 0xa1 (decSubtrees 0xa1) r with
      | some (e, []) => if p.isSome ∨ e.isSome then some ⟨p, e⟩ else none
      | _ => none
    | none => none
  | _ => none

/-- An extension value: the OCTET STRING contents must be exactly one DER value. -/
def decValue {α : Type} (dec : Value → Option α) (octs : List Nat) : Option α :=
  match decode octs with
  | some v => dec v
  | none => none

end LeanTLS.Der
