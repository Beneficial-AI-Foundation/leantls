import LeanTLS.Der.X509Spec
/-!
# Distinguished-name matching (RFC 5280 §7.1, a documented strict subset)

RFC 5280 §7.1: "Two naming attributes match if the attribute types are the same and the
values of the attributes are an exact match after processing with the string preparation
algorithm. Two relative distinguished names RDN1 and RDN2 match if they have the same number of
naming attributes and for each naming attribute in RDN1 there is a matching naming attribute in
RDN2. Two distinguished names DN1 and DN2 match if they have the same number of RDNs, for each
RDN in DN1 there is a matching RDN in DN2, and the matching RDNs appear in the same order in both
DNs." String preparation is RFC 4518 for PrintableString and UTF8String values.

What LeanTLS implements (`NameMatch`, the specification; `nameMatch`, the code;
`nameMatch_iff`):
* names: the same number of RDNs, matching in order;
* RDNs (`SET OF AttributeTypeAndValue`): the same number of attributes, every attribute of
  each side matches one of the other side. **The order of the SET OF elements does not matter**
  (and is not checked by the parser); requiring the match in both directions is stricter than
  the RFC sentence, which asks it only from RDN1 to RDN2;
* attributes: the same type OID, and values that match:
  - two PrintableString / UTF8String values (in any combination) match when their
    `prepWords` agree: ASCII letters case-folded, leading/trailing spaces dropped, every inner
    run of spaces counted as one (RFC 4518 §2.2 case folding for ASCII, §2.6.1 insignificant
    space handling). Non-ASCII octets are compared as they are: no Unicode normalization
    (NFKC) or non-ASCII case folding, so two values the RFC would equate only after those
    steps do **not** match here (the chain is refused: fail closed);
  - any other primitive values match only with the same tag and the same octets (RFC 5280
    §7.1 lets values of different string types be treated as different);
  - constructed values match only when their DER encodings are equal.
Every pair of names that `nameMatch` accepts is a match under RFC 5280 §7.1 whenever the RFC 4518
preparation of the values agrees with `prepWords` on the words it produces; the converse fails
only for non-ASCII case/normalization differences and the one-directional RDN rule.
-/
namespace LeanTLS.Der

/-- PrintableString (19) and UTF8String (12): the directory string types RFC 5280 §7.1
    prepares before comparison. -/
def prepTag (t : Nat) : Bool := t == 0x13 || t == 0x0c

/-- ASCII case folding of one octet. -/
def lowerAscii (o : Nat) : Nat := if 65 ≤ o ∧ o ≤ 90 then o + 32 else o

/-- The words of a prepared value: ASCII-lowercased, split at spaces, empty words dropped. -/
def prepWords (c : List Nat) : List (List Nat) :=
  ((c.map lowerAscii).splitOn 0x20).filter (· ≠ [])

/-! ## Specification -/

/-- Two attribute values match. -/
def ValueMatch : Value → Value → Prop
  | .prim t₁ c₁, .prim t₂ c₂ =>
    (prepTag t₁ = true ∧ prepTag t₂ = true ∧ prepWords c₁ = prepWords c₂) ∨ (t₁ = t₂ ∧ c₁ = c₂)
  | v, w => v.encode = w.encode

/-- Two `AttributeTypeAndValue`s match: same type, matching values. -/
def AtvMatch (a b : Atv) : Prop := a.1 = b.1 ∧ ValueMatch a.2 b.2

/-- Two RDNs match: same size, every attribute of each matches one of the other. -/
def RdnMatch (r₁ r₂ : Rdn) : Prop :=
  r₁.length = r₂.length ∧ (∀ a ∈ r₁, ∃ b ∈ r₂, AtvMatch a b) ∧ (∀ b ∈ r₂, ∃ a ∈ r₁, AtvMatch a b)

/-- Two names match: the same number of RDNs, matching in order. -/
def NameMatch : Name → Name → Prop
  | [], [] => True
  | r₁ :: n₁, r₂ :: n₂ => RdnMatch r₁ r₂ ∧ NameMatch n₁ n₂
  | _, _ => False

/-! ## Code -/

def valueMatch : Value → Value → Bool
  | .prim t₁ c₁, .prim t₂ c₂ =>
    (prepTag t₁ && prepTag t₂ && prepWords c₁ == prepWords c₂) || (t₁ == t₂ && c₁ == c₂)
  | v, w => v.encode == w.encode

def atvMatch (a b : Atv) : Bool := a.1 == b.1 && valueMatch a.2 b.2

def rdnMatch (r₁ r₂ : Rdn) : Bool :=
  r₁.length == r₂.length && r₁.all (fun a => r₂.any (atvMatch a)) &&
    r₂.all (fun b => r₁.any (atvMatch · b))

def nameMatch : Name → Name → Bool
  | [], [] => true
  | r₁ :: n₁, r₂ :: n₂ => rdnMatch r₁ r₂ && nameMatch n₁ n₂
  | _, _ => false

/-! ## Proofs -/

theorem valueMatch_iff (v w : Value) : valueMatch v w = true ↔ ValueMatch v w := by
  cases v <;> cases w <;> simp [valueMatch, ValueMatch, and_assoc]

theorem atvMatch_iff (a b : Atv) : atvMatch a b = true ↔ AtvMatch a b := by
  simp [atvMatch, AtvMatch, valueMatch_iff]

theorem rdnMatch_iff (r₁ r₂ : Rdn) : rdnMatch r₁ r₂ = true ↔ RdnMatch r₁ r₂ := by
  simp [rdnMatch, RdnMatch, atvMatch_iff, and_assoc]

/-- **The code's name comparison is `NameMatch`.** -/
theorem nameMatch_iff : ∀ n₁ n₂ : Name, nameMatch n₁ n₂ = true ↔ NameMatch n₁ n₂
  | [], [] => by simp [nameMatch, NameMatch]
  | [], _ :: _ => by simp [nameMatch, NameMatch]
  | _ :: _, [] => by simp [nameMatch, NameMatch]
  | r₁ :: n₁, r₂ :: n₂ => by
    simp only [nameMatch, NameMatch, Bool.and_eq_true, rdnMatch_iff, nameMatch_iff n₁ n₂]

theorem valueMatch_refl (v : Value) : ValueMatch v v := by
  cases v <;> simp [ValueMatch]

theorem rdnMatch_refl (r : Rdn) : RdnMatch r r :=
  ⟨rfl, fun a ha => ⟨a, ha, rfl, valueMatch_refl _⟩, fun b hb => ⟨b, hb, rfl, valueMatch_refl _⟩⟩

/-- Every name matches itself (so byte-identical issuer/subject fields always chain). -/
theorem nameMatch_refl : ∀ n : Name, NameMatch n n
  | [] => trivial
  | r :: n => ⟨rdnMatch_refl r, nameMatch_refl n⟩

/-- **SET OF order does not matter**: permuting the attributes of an RDN keeps the match. -/
theorem rdnMatch_perm {r₁ r₂ : Rdn} (h : r₁.Perm r₂) : RdnMatch r₁ r₂ :=
  ⟨h.length_eq, fun a ha => ⟨a, h.mem_iff.1 ha, rfl, valueMatch_refl _⟩,
    fun b hb => ⟨b, h.mem_iff.2 hb, rfl, valueMatch_refl _⟩⟩

/-- ASCII case and insignificant spaces are ignored between PrintableString/UTF8String values
    (example: `"Example  CA "` matches `"example ca"`). -/
example : ValueMatch (.prim 0x13 ("Example  CA ".toList.map Char.toNat))
    (.prim 0x0c ("example ca".toList.map Char.toNat)) :=
  (valueMatch_iff _ _).1 (by decide +kernel)

end LeanTLS.Der
