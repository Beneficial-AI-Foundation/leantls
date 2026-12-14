import LeanTLS.Server
import LeanTLS.CT.LadderProps
/-!
# Specs: private keys, signing side channels, verification soundness, the X25519 ladder

All inputs (∀) unless marked as a known-answer test.

* **X25519 ladder = textbook ladder** (`ladderXZ_eq_ref`): the RFC 7748 ladder (conditional
  swaps, fused formulas, `a24 = 121665`) returns the same projective `(X, Z)` as the textbook
  Montgomery ladder that branches on each bit and uses the textbook x-only doubling
  (`(A+2)/4 = 121666`) and differential addition. Not proved: that these formulas are the
  group law of Curve25519 (that needs the curve's group law); the RFC 7748 vectors cover it.
* **ECDSA verification** (`ecdsaVerify_sound`, `verifyDer_sound`): accepting implies
  `1 ≤ r, s < n`, a public key that decodes to a point on the curve, and the SEC1 §4.1.4
  equation `x(u1·G + u2·Q) ≡ r (mod n)` with `u1 = e·s⁻¹`, `u2 = r·s⁻¹`.
* **RSA verification** (`vp1_sound`, `verifyPkcs1_sound`, `verifyPss_sound`): every check of
  RFC 8017 §8.2.2 / §9.2 (PKCS#1 v1.5) and §8.1.2 / §9.1.2 (PSS) holds when the verifier
  accepts.
* Known-answer tests (`native_decide`, which trusts the compiler): OpenSSL-made test keys load,
  pass the self-test and sign; a key with a wrong private exponent or a wrong public point is
  rejected.
-/
namespace LeanTLS.Spec.KeysProps
open LeanTLS

/-! ## X25519: the ladder is the textbook Montgomery ladder -/

section X
open X25519

/-- Textbook x-only doubling (Montgomery 1987; Costello–Smith 2017, Alg. 2):
`X' = (X+Z)²(X−Z)²`, `Z' = 4XZ·((X−Z)² + ((A+2)/4)·4XZ)` with `A = 486662`. -/
def xDBL (P : Nat × Nat) : Nat × Nat :=
  let s := fmul (fadd P.1 P.2) (fadd P.1 P.2)
  let d := fmul (fsub P.1 P.2) (fsub P.1 P.2)
  let f := fsub s d
  (fmul s d, fmul f (fadd d (fmul 121666 f)))

/-- Textbook differential addition (Costello–Smith 2017, Alg. 1) with difference `(u : 1)`:
`X' = [(XP−ZP)(XQ+ZQ) + (XP+ZP)(XQ−ZQ)]²`, `Z' = u·[(XP−ZP)(XQ+ZQ) − (XP+ZP)(XQ−ZQ)]²`. -/
def xADD (u : Nat) (P Q : Nat × Nat) : Nat × Nat :=
  let a := fmul (fsub P.1 P.2) (fadd Q.1 Q.2)
  let b := fmul (fadd P.1 P.2) (fsub Q.1 Q.2)
  (fmul (fadd a b) (fadd a b), fmul u (fmul (fsub a b) (fsub a b)))

/-- Textbook ladder step: keeps `R1 − R0 = P` and branches on the bit. -/
def refStep (u : Nat) (R : (Nat × Nat) × (Nat × Nat)) (bit : Bool) : (Nat × Nat) × (Nat × Nat) :=
  if bit then (xADD u R.1 R.2, xDBL R.2) else (xDBL R.1, xADD u R.1 R.2)

/-- Textbook Montgomery ladder over bits 254 … 0, from `(R0, R1) = (∞, P) = ((1:0), (u:1))`. -/
def ladderRef (k u : Nat) : Nat × Nat :=
  ((List.range 255).reverse.foldl (fun R t => refStep u R (k.testBit t)) ((1, 0), (u, 1))).1

theorem p_eq : p = 57896044618658097711785492504343953926634992332820282019728792003956564819949 := by
  decide +kernel

theorem fadd_comm (a b : Nat) : fadd a b = fadd b a := by unfold fadd; rw [Nat.add_comm]
theorem fmul_comm (a b : Nat) : fmul a b = fmul b a := by unfold fmul; rw [Nat.mul_comm]

private theorem sq_mod_of_add (M x y : Nat) (h : x + y = M) : x * x % M = y * y % M := by
  have e : x * x + M * y = y * y + M * x := by subst h; grind
  have := congrArg (· % M) e
  simpa [Nat.add_mul_mod_self_left] using this

theorem fsub_sq (a b : Nat) : fmul (fsub a b) (fsub a b) = fmul (fsub b a) (fsub b a) := by
  unfold fmul
  rcases (show fsub a b + fsub b a = 0 ∨ fsub a b + fsub b a = p by
      unfold fsub; rw [p_eq]; omega) with h | h
  · have h1 : fsub a b = 0 := by omega
    have h2 : fsub b a = 0 := by omega
    rw [h1, h2]
  · exact sq_mod_of_add p _ _ h

/-- Differential addition is symmetric in its two inputs. -/
theorem xADD_comm (u : Nat) (P Q : Nat × Nat) : xADD u P Q = xADD u Q P := by
  unfold xADD
  simp only [fmul_comm (fsub P.1 P.2), fmul_comm (fadd P.1 P.2)]
  rw [fadd_comm (fmul (fadd Q.1 Q.2) _), fsub_sq (fmul (fadd Q.1 Q.2) _)]

/-- The RFC's doubling (`AA + 121665·E`) equals the textbook one (`BB + 121666·E`). -/
theorem dbl_z (AA BB : Nat) (ha : AA < p) :
    fadd AA (fmul a24 (fsub AA BB)) = fadd BB (fmul 121666 (fsub AA BB)) := by
  unfold fadd fmul fsub a24
  rw [p_eq] at ha ⊢
  omega

/-- Which registers hold `(R0, R1)`: swapped when the stored `swap` flag is set. -/
def view (st : LadderState) : (Nat × Nat) × (Nat × Nat) :=
  if st.2.2.2.2 then ((st.2.2.1, st.2.2.2.1), (st.1, st.2.1)) else ((st.1, st.2.1), (st.2.2.1, st.2.2.2.1))

theorem fmul_lt (a b : Nat) : fmul a b < p := Nat.mod_lt _ (by rw [p_eq]; decide)

theorem step_view (u : Nat) (st : LadderState) (kt : Bool) :
    view (ladderStep u st kt) = refStep u (view st) kt := by
  obtain ⟨x2, z2, x3, z3, s⟩ := st
  have hd : ∀ X Z : Nat, xDBL (X, Z) =
      (fmul (fmul (fadd X Z) (fadd X Z)) (fmul (fsub X Z) (fsub X Z)),
       fmul (fsub (fmul (fadd X Z) (fadd X Z)) (fmul (fsub X Z) (fsub X Z)))
         (fadd (fmul (fadd X Z) (fadd X Z))
           (fmul a24 (fsub (fmul (fadd X Z) (fadd X Z)) (fmul (fsub X Z) (fsub X Z)))))) := by
    intro X Z
    simp only [xDBL]
    rw [dbl_z _ _ (fmul_lt _ _)]
  cases s <;> cases kt <;>
    simp only [ladderStep, refStep, view, cswap_eq, Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, hd, Prod.mk.injEq, and_true, true_and] <;>
    first | rfl | (rw [xADD_comm]; rfl)

theorem fold_view (u : Nat) (k : Nat) : ∀ (l : List Nat) (st : LadderState),
    view (l.foldl (fun st t => ladderStep u st (k.testBit t)) st) =
      l.foldl (fun R t => refStep u R (k.testBit t)) (view st)
  | [], _ => rfl
  | t :: l, st => by
    simp only [List.foldl_cons]
    rw [fold_view u k l, step_view]

/-- **The X25519 ladder is the textbook Montgomery ladder**, for every scalar and u-coordinate:
the RFC 7748 implementation (arithmetic conditional swaps, `a24 = 121665` on `AA`) returns the
same projective `(X, Z)` as the ladder that branches on each bit with the textbook formulas.
A ladder with a wrong swap schedule, a missing final swap, a wrong constant or the base
coordinate in the wrong place fails this. -/
theorem ladderXZ_eq_ref (k u : Nat) : ladderXZ k u = ladderRef k u := by
  rw [ladderXZ_def]
  unfold ladderRef
  rw [show (((1, 0), (u, 1)) : (Nat × Nat) × (Nat × Nat)) = view (1, 0, u, 1, false) from rfl,
    ← fold_view]
  generalize (List.range 255).reverse.foldl _ _ = st
  obtain ⟨x2, z2, x3, z3, s⟩ := st
  cases s <;> simp [ladderFinish, view, cswap_eq]

/-- Hence X25519 is the textbook ladder followed by `X · Z⁻¹` and the encoding. -/
theorem x25519_eq_ref (k u : ByteArray) :
    x25519 k u = encodeU (fmul (ladderRef (decodeScalar k) (decodeU u)).1
      (finv (ladderRef (decodeScalar k) (decodeU u)).2)) := by
  simp only [x25519_eq_nat, x25519Nat, ladder, ladderXZ_eq_ref]

end X

/-! ## ECDSA verification soundness (all inputs) -/

/-- An accepted ECDSA signature satisfies every check of SEC1 §4.1.4: `1 ≤ r, s < n` (step 1),
and with `w = s⁻¹ = s^(n-2) mod n`, `u1 = e·w`, `u2 = r·w` (steps 4–5), the point
`u1·G + u2·Q` is not ∞ and its x-coordinate is `r` mod `n` (steps 5–8). -/
theorem ecdsaVerify_sound (c : EC.Curve) (q : EC.Curve.Jac) (digest : ByteArray) (r s : Nat)
    (h : c.ecdsaVerify q digest r s = true) :
    1 ≤ r ∧ r < c.n ∧ 1 ≤ s ∧ s < c.n ∧
      let nBits := Nat.log2 c.n + 1
      let e := if 8 * digest.size > nBits then decodeBE digest >>> (8 * digest.size - nBits)
        else decodeBE digest
      let w := s ^ (c.n - 2) % c.n
      ∃ x y, c.toAffine (c.add (c.smul (e * w % c.n) c.G) (c.smul (r * w % c.n) q)) = some (x, y) ∧
        x % c.n = r := by
  have hr := c.ecdsaVerify_range q digest r s h
  refine ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, ?_⟩
  unfold EC.Curve.ecdsaVerify at h
  split at h
  · cases h
  · simp only [RSA.powMod_eq] at h
    split at h
    · cases h
    · rename_i x y hxy
      exact ⟨x, y, hxy, by simpa using h⟩

/-- `verifyDer` accepts only if the public key decodes to an affine point **on the curve**, the
DER signature parses, `r` and `s` are in `[1, n-1]`, and the ECDSA equation holds. -/
theorem verifyDer_sound (c : EC.Curve) (pub : ByteArray) (hsh : RSA.Hash) (msg sig : ByteArray)
    (h : EC.verifyDer c pub hsh msg sig = true) :
    ∃ x y r s, c.decodePoint pub = some (x, y, 1) ∧ c.onCurve x y = true ∧
      EC.parseSig sig = some (r, s) ∧ 1 ≤ r ∧ r < c.n ∧ 1 ≤ s ∧ s < c.n ∧
      c.ecdsaVerify (x, y, 1) (hsh.digest msg) r s = true := by
  unfold EC.verifyDer at h
  split at h
  · rename_i q r s hq hs
    obtain ⟨x, y, rfl, hon, -, -⟩ := c.decodePoint_sound pub q hq
    have hr := c.ecdsaVerify_range _ _ r s h
    exact ⟨x, y, r, s, hq, hon, hs, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2, h⟩
  · cases h

/-! ## RSA verification soundness (all inputs) -/

/-- RSAVP1 (RFC 8017 §5.2.2, §8.2.2 step 1–2): the signature has exactly `k` bytes, its integer
`s` is `< n`, and the result is `s^e mod n`. -/
theorem vp1_sound (pk : RSA.PublicKey) (sig : ByteArray) (m : Nat) (h : RSA.vp1 pk sig = some m) :
    sig.size = pk.k ∧ decodeBE sig < pk.n ∧ m = decodeBE sig ^ pk.e % pk.n := by
  unfold RSA.vp1 at h
  simp only at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
    cases h
    exact ⟨hc.1, hc.2, RSA.powMod_eq _ _ _⟩
  · cases h

/-- RSASSA-PKCS1-v1_5 verification (RFC 8017 §8.2.2): accepted only if the signature passes
RSAVP1's length and range checks and `s^e mod n`, as `k` bytes, is exactly the
EMSA-PKCS1-v1_5 encoding `00 01 FF…FF 00 ‖ DigestInfo(Hash(msg))`. -/
theorem verifyPkcs1_sound (pk : RSA.PublicKey) (hsh : RSA.Hash) (msg sig : ByteArray)
    (h : RSA.verifyPkcs1 pk hsh msg sig = true) :
    sig.size = pk.k ∧ decodeBE sig < pk.n ∧
      RSA.emsaPkcs1 hsh msg pk.k = some (beN pk.k (decodeBE sig ^ pk.e % pk.n)) := by
  unfold RSA.verifyPkcs1 at h
  split at h
  · rename_i m em hm he
    obtain ⟨h1, h2, rfl⟩ := vp1_sound pk sig m hm
    simp only [beq_iff_eq] at h
    exact ⟨h1, h2, by rw [he, h]⟩
  · cases h

theorem foldl_or_eq_zero (l : List Nat) (f : Nat → UInt8) (x : UInt8)
    (h : l.foldl (fun acc i => acc ||| f i) x = 0) : x = 0 ∧ ∀ i ∈ l, f i = 0 := by
  induction l generalizing x with
  | nil => simpa using h
  | cons a t ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := ih _ h
    obtain ⟨hx, ha⟩ := UInt8.or_eq_zero_iff.1 h1
    refine ⟨hx, fun i hi => ?_⟩
    cases hi with
    | head => exact ha
    | tail _ hi => exact h2 i hi

/-- `ctEq` is sound: it returns `true` only for equal byte arrays. -/
theorem ctEq_true_eq (a b : ByteArray) (h : ctEq a b = true) : a = b := by
  simp only [ctEq_def, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hs, hf⟩ := h
  have ⟨_, hall⟩ := foldl_or_eq_zero _ _ _ hf
  apply ByteArray.ext
  apply Array.ext
  · exact hs
  · intro i h1 h2
    have hx := hall i (List.mem_range.2 h1)
    have e : byteAt a i = byteAt b i := UInt8.xor_eq_zero_iff.1 hx
    rwa [byteAt_eq _ _ h1, byteAt_eq _ _ h2] at e

/-- RSASSA-PSS verification (RFC 8017 §8.1.2, EMSA-PSS-VERIFY §9.1.2 with salt length `sLen`):
accepted only if every check of the RFC holds, in its order:
RSAVP1 length and range (§8.1.2 step 1–2); `m` fits in `emLen` bytes and
`emLen ≥ hLen + sLen + 2` (step 3); trailer byte `0xbc` (step 4); the top `8·emLen − emBits`
bits of `maskedDB` are zero (step 6); `PS` is all zeros followed by `0x01` (step 10); and
`H = Hash(0x00⁸ ‖ Hash(M) ‖ salt)` with `salt` the last `sLen` bytes of `DB` (steps 11–14). -/
theorem verifyPssSalt_sound (pk : RSA.PublicKey) (h : RSA.Hash) (sLen : Nat) (msg sig : ByteArray)
    (hv : RSA.verifyPssSalt pk h sLen msg sig = true) :
    let emBits := Nat.log2 pk.n + 1 - 1
    let emLen := (emBits + 7) / 8
    let m := decodeBE sig ^ pk.e % pk.n
    let em := beN emLen m
    let maskedDB := em.extract 0 (emLen - h.len - 1)
    let H := em.extract (emLen - h.len - 1) (emLen - 1)
    let topBits := 8 * emLen - emBits
    let topMask : UInt8 := (0xff : UInt8) >>> topBits.toUInt8
    let db0 := xorWith maskedDB (RSA.mgf1 h H (emLen - h.len - 1))
    let db := db0.set! 0 (byteAt db0 0 &&& topMask)
    let psLen := emLen - h.len - sLen - 2
    sig.size = pk.k ∧ decodeBE sig < pk.n ∧
    m < 2 ^ (8 * emLen) ∧ h.len + sLen + 2 ≤ emLen ∧
    byteAt em (emLen - 1) = 0xbc ∧
    (0 < topBits → byteAt maskedDB 0 &&& ~~~topMask = 0) ∧
    (∀ i < psLen, byteAt db i = 0) ∧ byteAt db psLen = 1 ∧
    H = h.digest (zeros 8 ++ h.digest msg ++ db.extract (db.size - sLen) db.size) := by
  unfold RSA.verifyPssSalt at hv
  split at hv
  · cases hv
  · rename_i m hm
    obtain ⟨h1, h2, rfl⟩ := vp1_sound pk sig m hm
    simp only at hv ⊢
    split at hv
    · cases hv
    rename_i c0
    unfold RSA.emsaPssVerify at hv
    simp only [beN_size] at hv
    split at hv
    · cases hv
    rename_i c1
    split at hv
    · cases hv
    rename_i c2
    split at hv
    · cases hv
    rename_i c3
    split at hv
    · cases hv
    rename_i c4
    have c5 := ctEq_true_eq _ _ hv
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le, Nat.not_lt, bne_iff_ne,
      ne_eq, Decidable.not_not, Bool.and_eq_true, not_and, List.any_eq_true, List.mem_range,
      not_exists] at c0 c1 c2 c3 c4
    refine ⟨h1, h2, c0, c1, c2, c3, fun i hi => c4.1 i hi, c4.2, c5⟩

/-- `verifyPss` (CertificateVerify, `sLen = hLen`) is `verifyPssSalt` with the hash length. -/
theorem verifyPss_sound (pk : RSA.PublicKey) (h : RSA.Hash) (msg sig : ByteArray)
    (hv : RSA.verifyPss pk h msg sig = true) :
    let emBits := Nat.log2 pk.n + 1 - 1
    let emLen := (emBits + 7) / 8
    let m := decodeBE sig ^ pk.e % pk.n
    let em := beN emLen m
    let maskedDB := em.extract 0 (emLen - h.len - 1)
    let H := em.extract (emLen - h.len - 1) (emLen - 1)
    let topBits := 8 * emLen - emBits
    let topMask : UInt8 := (0xff : UInt8) >>> topBits.toUInt8
    let db0 := xorWith maskedDB (RSA.mgf1 h H (emLen - h.len - 1))
    let db := db0.set! 0 (byteAt db0 0 &&& topMask)
    let psLen := emLen - h.len - h.len - 2
    sig.size = pk.k ∧ decodeBE sig < pk.n ∧
    m < 2 ^ (8 * emLen) ∧ h.len + h.len + 2 ≤ emLen ∧
    byteAt em (emLen - 1) = 0xbc ∧
    (0 < topBits → byteAt maskedDB 0 &&& ~~~topMask = 0) ∧
    (∀ i < psLen, byteAt db i = 0) ∧ byteAt db psLen = 1 ∧
    H = h.digest (zeros 8 ++ h.digest msg ++ db.extract (db.size - h.len) db.size) :=
  verifyPssSalt_sound pk h h.len msg sig hv

/-! ## Known-answer tests: key loading (`native_decide`)

Test-only keys made with OpenSSL 4.1 (`openssl genrsa 1024`, `openssl ecparam -name prime256v1
-genkey`) and self-signed certificates for them (`openssl req -x509`). `rsaKeyBadDPem` is
`rsaKeyPem` with the last byte of the private exponent `d` changed (`openssl rsa -check`
reports "d e not congruent to 1"); before this fix LeanTLS loaded it. -/

def rsaCertPem : String :=
  "-----BEGIN CERTIFICATE-----\nMIIB4TCCAUqgAwIBAgIUHd3SeCRE4ZfjAuXTDjPR3hXOCv0wDQYJKoZIhvcNAQEL\nBQAwEzERMA8GA1UEAwwIcnNhLnRlc3QwHhcNMjYxMjExMTUwNjM1WhcNMzYxMjA4\nMTUwNjM1WjATMREwDwYDVQQDDAhyc2EudGVzdDCBnzANBgkqhkiG9w0BAQEFAAOB\njQAwgYkCgYEAnOc584yRNw9EFOtGOczgqi91D2ZliTv9/cTUf/QYv2MML2Le81ph\ny6mGApmTZinSoFIyVALQFy0IFRo7V55zGEdPtqTqAKKbX0a5uw+UsN3Ekwio/73e\nDyKZUcB74c39E3i+GjoBtnC9wL42MOlyAWlneYkoxWjYposly1VTfBkCAwEAAaMy\nMDAwHQYDVR0OBBYEFIRQZO3Vtt9xY5Ap2+EInqCBD9P0MA8GA1UdEwEB/wQFMAMB\nAf8wDQYJKoZIhvcNAQELBQADgYEAh5dxnQz1b85SLXwIHmJDgSsKB0m9fAAWNDwK\nbw0VeTQixOLne44LuLxOh4LqV2xNy4TDBA/XXxuihkJHzg2DZaP5nBZ4BWI69mtQ\ngxlnfq0xsIb1ZOFZ5bZYVwjx34ycd5mJ3OkUfuB+UibjCqtvP440rB7yquxHgjrW\nqd3S/JY=\n-----END CERTIFICATE-----\n"

def rsaKeyPem : String :=
  "-----BEGIN RSA PRIVATE KEY-----\nMIICXQIBAAKBgQCc5znzjJE3D0QU60Y5zOCqL3UPZmWJO/39xNR/9Bi/YwwvYt7z\nWmHLqYYCmZNmKdKgUjJUAtAXLQgVGjtXnnMYR0+2pOoAoptfRrm7D5Sw3cSTCKj/\nvd4PIplRwHvhzf0TeL4aOgG2cL3AvjYw6XIBaWd5iSjFaNimiyXLVVN8GQIDAQAB\nAoGAQ58wDbQ2Xal5qR5hLMYMyawcYl+6QPQXGki7YM394HY6qS2Ocwkv/st4EyTH\nLw+1VB04zZZMwsBIrHeavb9vUImESr9g5YPaTnj6QcjGV4VpUykVEUVP8fWW/CJ6\nCK0G+i3g8JR+6dKmBPl+TNlWP0NWz3wtm6MBmUNZPvW8zPUCQQDP9CbKGRbyHjTs\nL9p57bHp74NguZQP6r5ntVl5HR8ztc15H3jMOinNFFXaWphMeTOJxZHGZtSeBaP5\ntdxmejzrAkEAwSeW0YwadB5EYbEyduO1v5djN98VvEco6LUPNJRzhcnzKLHQX8NE\nu6nbIzNRtAdYg22jLU7O1/3QkvSOtukaCwJBAI9WVepVsug+g/IM5gXHHiwGaMMi\nB3mVL5sieEKwHRKyjKehVs1GhguSqb6xVWrY2/pp0Ro1RPaLIsR7YyjLtvMCQCkC\nGLkgf7VLf8Ul88reCYZFw+Dm0hyJFxxg5HuLUQOEnsVzCwRp1rvpEgdlK+GG9bnh\nmxVReATPdGre1TXsQ4UCQQCaHrrIKZCsPm0C3ASBDhvdAxo7qkrnaHd/IA2KuEYd\nD6M3d/AkaYjDsN34BgoJ6jc6qxhz8bi9ZfecND/BhJho\n-----END RSA PRIVATE KEY-----\n"

def rsaKeyBadDPem : String :=
  "-----BEGIN RSA PRIVATE KEY-----\nMIICXQIBAAKBgQCc5znzjJE3D0QU60Y5zOCqL3UPZmWJO/39xNR/9Bi/YwwvYt7z\nWmHLqYYCmZNmKdKgUjJUAtAXLQgVGjtXnnMYR0+2pOoAoptfRrm7D5Sw3cSTCKj/\nvd4PIplRwHvhzf0TeL4aOgG2cL3AvjYw6XIBaWd5iSjFaNimiyXLVVN8GQIDAQAB\nAoGAQ58wDbQ2Xal5qR5hLMYMyawcYl+6QPQXGki7YM394HY6qS2Ocwkv/st4EyTH\nLw+1VB04zZZMwsBIrHeavb9vUImESr9g5YPaTnj6QcjGV4VpUykVEUVP8fWW/CJ6\nCK0G+i3g8JR+6dKmBPl+TNlWP0NWz3wtm6MBmUNZPvW8zPcCQQDP9CbKGRbyHjTs\nL9p57bHp74NguZQP6r5ntVl5HR8ztc15H3jMOinNFFXaWphMeTOJxZHGZtSeBaP5\ntdxmejzrAkEAwSeW0YwadB5EYbEyduO1v5djN98VvEco6LUPNJRzhcnzKLHQX8NE\nu6nbIzNRtAdYg22jLU7O1/3QkvSOtukaCwJBAI9WVepVsug+g/IM5gXHHiwGaMMi\nB3mVL5sieEKwHRKyjKehVs1GhguSqb6xVWrY2/pp0Ro1RPaLIsR7YyjLtvMCQCkC\nGLkgf7VLf8Ul88reCYZFw+Dm0hyJFxxg5HuLUQOEnsVzCwRp1rvpEgdlK+GG9bnh\nmxVReATPdGre1TXsQ4UCQQCaHrrIKZCsPm0C3ASBDhvdAxo7qkrnaHd/IA2KuEYd\nD6M3d/AkaYjDsN34BgoJ6jc6qxhz8bi9ZfecND/BhJho\n-----END RSA PRIVATE KEY-----\n"

def ecCertPem : String :=
  "-----BEGIN CERTIFICATE-----\nMIIBVzCB/qADAgECAhQlfaASU/7xT0QSaTJbgdCFVHWsbDAKBggqhkjOPQQDAjAS\nMRAwDgYDVQQDDAdlYy50ZXN0MB4XDTI2MTIxMTE1MDYzNVoXDTM2MTIwODE1MDYz\nNVowEjEQMA4GA1UEAwwHZWMudGVzdDBZMBMGByqGSM49AgEGCCqGSM49AwEHA0IA\nBOsw8AgEW63FTfX8vGW5Ie/WIYfymwCH1XWlB/rKwlMMFuQ6LAi2ZeKhSmMtqccC\nzJmW2NT0W1SvUZZ/5tI7cDGjMjAwMB0GA1UdDgQWBBSEzW45uqEttdPUJUOQAdUc\n0bpEKjAPBgNVHRMBAf8EBTADAQH/MAoGCCqGSM49BAMCA0gAMEUCIQCOj7C1JgWy\n+dCQhnnNPa2Cg0YnA7Xj/ljSUu0jP9eCrQIgCiijU/+G5zSey9oloXEcKz7iXwLb\nMYBONPcPRXE150w=\n-----END CERTIFICATE-----\n"

def ecKeyPem : String :=
  "-----BEGIN EC PRIVATE KEY-----\nMHcCAQEEIEEtSuCIhSEIhAZhJAbo/xN2AiEJrJ4kt5iESZ+lUFb5oAoGCCqGSM49\nAwEHoUQDQgAE6zDwCARbrcVN9fy8Zbkh79Yhh/KbAIfVdaUH+srCUwwW5DosCLZl\n4qFKYy2pxwLMmZbY1PRbVK9Rln/m0jtwMQ==\n-----END EC PRIVATE KEY-----\n"


/-- An RSA certificate and its key load. -/
theorem ofPem_rsa_ok : (Server.Identity.ofPem rsaCertPem rsaKeyPem).toBool = true := by native_decide
/-- A P-256 certificate and its key load. -/
theorem ofPem_ec_ok : (Server.Identity.ofPem ecCertPem ecKeyPem).toBool = true := by native_decide
/-- The RSA key with a wrong private exponent is rejected. -/
theorem ofPem_rsa_bad_d : (Server.Identity.ofPem rsaCertPem rsaKeyBadDPem).toBool = false := by native_decide
/-- A key for another certificate is rejected (both ways). -/
theorem ofPem_crossed : (Server.Identity.ofPem rsaCertPem ecKeyPem).toBool = false ∧
    (Server.Identity.ofPem ecCertPem rsaKeyPem).toBool = false := by native_decide

def rsaN : Nat := 0x9ce739f38c91370f4414eb4639cce0aa2f750f6665893bfdfdc4d47ff418bf630c2f62def35a61cba9860299936629d2a052325402d0172d08151a3b579e7318474fb6a4ea00a29b5f46b9bb0f94b0ddc49308a8ffbdde0f229951c07be1cdfd1378be1a3a01b670bdc0be3630e972016967798928c568d8a68b25cb55537c19
def rsaD : Nat := 0x439f300db4365da979a91e612cc60cc9ac1c625fba40f4171a48bb60cdfde0763aa92d8e73092ffecb781324c72f0fb5541d38cd964cc2c048ac779abdbf6f5089844abf60e583da4e78fa41c8c657856953291511454ff1f596fc227a08ad06fa2de0f0947ee9d2a604f97e4cd9563f4356cf7c2d9ba3019943593ef5bcccf5
def rsaP : Nat := 0xcff426ca1916f21e34ec2fda79edb1e9ef8360b9940feabe67b559791d1f33b5cd791f78cc3a29cd1455da5a984c793389c591c666d49e05a3f9b5dc667a3ceb
def rsaQ : Nat := 0xc12796d18c1a741e4461b13276e3b5bf976337df15bc4728e8b50f34947385c9f328b1d05fc344bba9db233351b40758836da32d4eced7fdd092f48eb6e91a0b
def ecD : Nat := 0x412d4ae0888521088406612406e8ff1376022109ac9e24b79884499fa55056f9
def ecPubBytes : ByteArray :=
  ofHex ("04eb30f008045badc54df5fcbc65b921efd62187f29b0087d575a507facac2530c" ++
    "16e43a2c08b665e2a14a632da9c702cc9996d8d4f45b54af51967fe6d23b7031")

/-- The parsed RSA key is the OpenSSL key, and it passes the full check. -/
theorem rsa_test_key_matches :
    (Sign.PrivKey.rsa rsaN 65537 rsaD rsaP rsaQ).matches (.rsa ⟨rsaN, 65537⟩) = true := by
  native_decide

/-- `smulFixed` computes OpenSSL's public point from the private scalar, and the key passes the
full check. -/
theorem ec_test_key_pub : Sign.ecPub ecD = some ecPubBytes := by native_decide
theorem ec_test_key_matches :
    (Sign.PrivKey.ec (beN 32 ecD) ecPubBytes).matches (.ec X509.OID_P256 ecPubBytes) = true := by
  native_decide

/-- The RSA-PSS signature the server makes for one transcript passes LeanTLS's own verifier and
equals the unblinded signature (all inputs: `Sign.pssSign_eq_ref`, `Sign.certVerify_verifies`). -/
theorem rsa_certVerify_kat :
    (match Sign.certVerify (.rsa rsaN 65537 rsaD rsaP rsaQ) (SHA256.hash (ofString "transcript"))
        (zeros 32) with
     | some (sc, sig) => sc == 0x0804 &&
        X509.verifyCertificateVerify (.rsa ⟨rsaN, 65537⟩) sc sig (SHA256.hash (ofString "transcript"))
     | none => false) = true := by
  native_decide

end LeanTLS.Spec.KeysProps
