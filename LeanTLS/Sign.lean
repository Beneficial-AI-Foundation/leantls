import LeanTLS.X509
import LeanTLS.Der.PrivKey
import LeanTLS.HKDF
/-!
# Signing: ECDSA P-256 (RFC 6979 nonces), RSA-PSS, and private keys from PEM

What a TLS *server* needs to prove possession of its certificate key in CertificateVerify.

* ECDSA nonces are deterministic (RFC 6979 §3.2, HMAC-SHA-256), so signing needs no randomness
  and is a pure function that specs can check against the RFC's vectors.
* RSA-PSS takes its salt as an argument (the IO layer passes fresh random bytes).
* Loading a key checks that it is a consistent key pair (`PrivKey.KeyOk`), that its public half
  is the certificate's key, and that a test signature verifies (`PrivKey.matches`).
* `certVerify` checks every signature it makes with the LeanTLS's own verifier (`X509.verifyCertificateVerify`, the one the client uses) before returning it
  (`certVerify_verifies`), so the server never sends a CertificateVerify a client would reject,
  and a faulty computation is not sent out.

## Side channels

Lean cannot state or prove timing, so this is what the code does, not a guarantee:
* ECDSA: the nonce multiplication `k·G` uses `EC.Curve.smulFixed` (`c.bits` = 256 iterations for
  every `k`, one doubling and one addition each, arithmetic selects), proved to return the same
  point as the old variable-time loop (`EC.Curve.smulFixed_eq_smul`). The nonce inverse
  `k⁻¹ mod n` is computed on a blinded value `k·b` (`invBlinded`).
* RSA: the private exponentiation runs on a blinded base `u·m` (`blindedPow`), with `u` derived
  from the private key and the per-signature salt, so the attacker does not know the value being
  exponentiated.
* Both are proved to return exactly what the unblinded code returned (`ecdsaSign_eq_ref`,
  `pssSign_eq_ref`).
* RSA private exponentiations use `RSA.powModCT` (square, multiply, arithmetic select for every
  bit of `d`; `RSA.powModCT_eq_pow`), not the square-and-multiply `RSA.powMod` that branches on
  each exponent bit.
* In the operation-trace model of `LeanTLS.Leak`, proved: `EC.Curve.smulFixed_trace` (the trace
  of `k·G` is the same for every `k`), `RSA.powModCT_trace_eq` (the same for every exponent of
  the same bit length), `X25519.ladderXZ_trace`; `EC.Curve.smul_not_constant_trace` shows the
  variable-time `smul` fails the model.
* What remains outside the model: `Nat` arithmetic is GMP-backed and variable-time in operand
  size; `EC.Curve.double`/`add` keep their branches for exceptional points (counted as one
  operation each). Measured by an independent review: `smulFixed`'s time still falls by about
  0.7 µs per leading zero bit of the nonce. The nonce is not blinded with a multiple of `n`
  (keeping `ecdsaSign_eq_ref` would need the group law, not proved here). These remove the
  largest leaks (nonce bit length in the iteration count, skipped additions, exponent-bit
  branches, unblinded exponentiation of attacker-known values), not all of them.
-/
namespace LeanTLS.Sign
open LeanTLS ASN1

/-! ## ECDSA -/

/-- `bits2int` (RFC 6979 §2.3.2): the leftmost `qlen` bits of `b` as an integer. -/
def bits2int (c : EC.Curve) (b : ByteArray) : Nat :=
  let qlen := Nat.log2 c.n + 1
  let v := decodeBE b
  if 8 * b.size > qlen then v >>> (8 * b.size - qlen) else v

/-- Concatenate HMAC outputs `V = HMAC_K(V)` until `len` bytes are collected. -/
def genT (k : ByteArray) : Nat → ByteArray → ByteArray → Nat → ByteArray × ByteArray
  | 0, v, t, _ => (t, v)
  | fuel + 1, v, t, len =>
    if t.size ≥ len then (t, v) else
    let v := hmac k v
    genT k fuel v (t ++ v) len

/-- Candidate loop of RFC 6979 §3.2 step h. -/
def nonceLoop (c : EC.Curve) : Nat → ByteArray → ByteArray → Option Nat
  | 0, _, _ => none
  | fuel + 1, k, v =>
    let (t, v) := genT k 8 v ByteArray.empty c.len
    let cand := bits2int c t
    if 1 ≤ cand && cand < c.n then some cand
    else
      let k := hmac k (v ++ u8 0)
      nonceLoop c fuel k (hmac k v)

/-- RFC 6979 deterministic nonce for private key `x` and message hash `h1` (HMAC-SHA-256). -/
def rfc6979 (c : EC.Curve) (x : Nat) (h1 : ByteArray) : Option Nat :=
  let xo := beN c.len x
  let ho := beN c.len (bits2int c h1 % c.n)
  let v := mapBytes (fun _ => 1) (zeros 32)
  let k := zeros 32
  let k := hmac k (v ++ u8 0 ++ xo ++ ho)
  let v := hmac k v
  let k := hmac k (v ++ u8 1 ++ xo ++ ho)
  let v := hmac k v
  nonceLoop c 32 k v

theorem nonceLoop_lt (c : EC.Curve) : ∀ (fuel : Nat) (k v : ByteArray) (cand : Nat),
    nonceLoop c fuel k v = some cand → 1 ≤ cand ∧ cand < c.n
  | 0, _, _, _, h => by simp [nonceLoop] at h
  | fuel + 1, k, v, cand, h => by
    unfold nonceLoop at h
    simp only at h
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      exact hc
    · exact nonceLoop_lt c fuel _ _ cand h

/-- RFC 6979 nonces are in `[1, n-1]`. -/
theorem rfc6979_lt (c : EC.Curve) (x : Nat) (h1 : ByteArray) (k : Nat) (h : rfc6979 c x h1 = some k) :
    1 ≤ k ∧ k < c.n :=
  nonceLoop_lt c 32 _ _ k h

/-- The unblinded, variable-time ECDSA signer that LeanTLS used before (reference for
`ecdsaSign_eq_ref`; not used at runtime). -/
def ecdsaSignRef (c : EC.Curve) (d : Nat) (digest : ByteArray) : Option (Nat × Nat) := do
  let k ← rfc6979 c d digest
  let (x, _) ← c.toAffine (c.smul k c.G)
  let r := x % c.n
  let e := bits2int c digest
  let s := RSA.powMod k (c.n - 2) c.n * ((e + r * d) % c.n) % c.n
  if r == 0 || s == 0 then none else some (r, s)

/-- `x · z` cancels a factor `y` when `y · z ≡ 1`: the unblinding step. -/
theorem unblind (n x y z : Nat) (h : y % n * z % n = 1) : y * x % n * z % n = x % n := by
  rw [Nat.mod_mul_mod] at h
  rw [Nat.mod_mul_mod, show y * x * z = x * (y * z) by rw [Nat.mul_comm y x, Nat.mul_assoc],
    Nat.mul_mod, h, Nat.mul_one, Nat.mod_mod]

/-- `k^(n-2) mod n` (the nonce inverse for prime `n`) computed on the blinded value `k·b`:
`(k·b)^(n-2) · b`. The check `b^(n-2)·b ≡ 1` always holds for prime `n` and `b ≠ 0`; if it ever
failed the unblinded value is returned. `invBlinded_eq` proves the result never changes. -/
def invBlinded (n k b : Nat) : Nat :=
  let t := RSA.powMod b (n - 2) n
  if t * b % n == 1 then RSA.powMod (k * b % n) (n - 2) n * b % n
  else RSA.powMod k (n - 2) n

theorem invBlinded_eq (n k b : Nat) : invBlinded n k b = RSA.powMod k (n - 2) n := by
  unfold invBlinded
  simp only [RSA.powMod_eq]
  split
  · rename_i h
    simp only [beq_iff_eq] at h
    rw [← Nat.pow_mod, Nat.mul_pow, Nat.mul_comm (k ^ (n - 2))]
    exact unblind n _ _ _ h
  · rfl

/-- Secret blinding factor in `[1, n-1]` for the nonce inverse: HMAC keyed with the private key,
so an attacker who knows the message cannot predict it. -/
def nonceBlind (c : EC.Curve) (d k : Nat) (digest : ByteArray) : Nat :=
  decodeBE (hmac (beN c.len d) (ofString "LeanTLS ECDSA nonce blinding" ++ beN c.len k ++ digest))
    % (c.n - 1) + 1

/-- ECDSA signature `(r, s)` of a message digest with private key `d` (SEC1 §4.1.3), nonce from
RFC 6979. `none` only in the negligible cases `r = 0` or `s = 0`. The nonce multiplication uses
the fixed-iteration `smulFixed` and the nonce inverse is blinded; `ecdsaSign_eq_ref` proves the
result is exactly that of `ecdsaSignRef`. -/
def ecdsaSign (c : EC.Curve) (d : Nat) (digest : ByteArray) : Option (Nat × Nat) := do
  let k ← rfc6979 c d digest
  let (x, _) ← c.toAffine (c.smulFixed k c.G)
  let r := x % c.n
  let e := bits2int c digest
  let s := invBlinded c.n k (nonceBlind c d k digest) * ((e + r * d) % c.n) % c.n
  if r == 0 || s == 0 then none else some (r, s)

/-- **The signer multiplies the nonce with `smulFixed`** (by definition, `rfl`), so
`EC.Curve.smulFixed_trace` is about the multiplication the signer performs. Lean's type system
cannot forbid calling the variable-time `EC.Curve.smul` on a secret; this statement names the
code, so a signer changed to another multiplication needs this statement changed too (a
functional theorem such as `ecdsaSign_eq_ref` would not notice). (`ecPub`, `EC.p256Keygen` and
`EC.p256Shared` also use `smulFixed`; that is checked by reading.) -/
theorem ecdsaSign_def (c : EC.Curve) (d : Nat) (digest : ByteArray) :
    ecdsaSign c d digest = (do
      let k ← rfc6979 c d digest
      let (x, _) ← c.toAffine (c.smulFixed k c.G)
      let r := x % c.n
      let e := bits2int c digest
      let s := invBlinded c.n k (nonceBlind c d k digest) * ((e + r * d) % c.n) % c.n
      if r == 0 || s == 0 then none else some (r, s)) := rfl

/-- **Side-channel hardening changes nothing functionally**: for every curve, key and digest,
the hardened signer returns exactly what the old variable-time signer returned. -/
theorem ecdsaSign_eq_ref (c : EC.Curve) (d : Nat) (digest : ByteArray) :
    ecdsaSign c d digest = ecdsaSignRef c d digest := by
  unfold ecdsaSign ecdsaSignRef
  cases hk : rfc6979 c d digest with
  | none => rfl
  | some k =>
    have hlt : k < 2 ^ c.bits := Nat.lt_trans (rfc6979_lt c d digest k hk).2 Nat.lt_log2_self
    simp only [Option.bind_eq_bind, Option.bind_some, c.smulFixed_eq_smul k c.G hlt, invBlinded_eq]

/-- Minimal big-endian bytes of `x` (at least one byte). -/
def minBE (x : Nat) : ByteArray := beN ((Nat.log2 x + 8) / 8) x

def derLen (n : Nat) : ByteArray :=
  if n < 128 then u8 n else if n < 256 then u8 0x81 ++ u8 n else u8 0x82 ++ be16 n

/-- DER INTEGER for a non-negative integer (a leading zero byte if the top bit is set). -/
def derInt (x : Nat) : ByteArray :=
  let b := minBE x
  let b := if byteAt b 0 ≥ 0x80 then u8 0 ++ b else b
  u8 2 ++ derLen b.size ++ b

/-- DER `ECDSA-Sig-Value ::= SEQUENCE { r INTEGER, s INTEGER }`. -/
def derSig (r s : Nat) : ByteArray :=
  let body := derInt r ++ derInt s
  u8 0x30 ++ derLen body.size ++ body

/-! ## RSA-PSS (RFC 8017 §8.1.1, §9.1.1) -/

/-- EMSA-PSS-ENCODE (RFC 8017 §9.1.1) with the given salt: the encoded message `EM`. -/
def pssEncode (n : Nat) (h : RSA.Hash) (msg salt : ByteArray) : Option ByteArray :=
  let modBits := Nat.log2 n + 1
  let emBits := modBits - 1
  let emLen := (emBits + 7) / 8
  let hLen := h.len
  let sLen := salt.size
  if emLen < hLen + sLen + 2 then none else
  let hh := h.digest (zeros 8 ++ h.digest msg ++ salt)
  let db := zeros (emLen - sLen - hLen - 2) ++ u8 1 ++ salt
  let masked := xorWith db (RSA.mgf1 h hh (emLen - hLen - 1))
  let topBits := 8 * emLen - emBits
  let topMask : UInt8 := (0xff : UInt8) >>> topBits.toUInt8
  let masked := masked.set! 0 (byteAt masked 0 &&& topMask)
  some (masked ++ hh ++ u8 0xbc)

/-- The unblinded signer LeanTLS used before: EMSA-PSS-ENCODE, then RSASP1 `m ^ d mod n`
(reference for `pssSign_eq_ref`; not used at runtime). -/
def pssSignRef (n d : Nat) (h : RSA.Hash) (msg salt : ByteArray) : Option ByteArray :=
  (pssEncode n h msg salt).map fun em => beN ((Nat.log2 n + 8) / 8) (RSA.powMod (decodeBE em) d n)

/-- Modular inverse by the extended Euclidean algorithm (`none` if `gcd(a, n) ≠ 1`). Callers
check the result, so this needs no proof. -/
def modInv (a n : Nat) : Option Nat :=
  go (2 * Nat.log2 n + 8) (a % n : Nat) n 1 0
where
  go : Nat → Int → Int → Int → Int → Option Nat
    | 0, _, _, _, _ => none
    | fuel + 1, r0, r1, s0, s1 =>
      if r1 == 0 then (if r0 == 1 then some (s0 % (n : Int)).toNat else none)
      else go fuel r1 (r0 - r0 / r1 * r1) s1 (s0 - r0 / r1 * s1)

/-- RSA blinding factor: HKDF keyed with the private exponent over the per-signature salt and
message, so it is fresh per signature and unknown to the attacker (the salt alone is public: it
can be recovered from the signature). -/
def rsaBlind (n d : Nat) (seed : ByteArray) : Nat :=
  let k := (Nat.log2 n + 8) / 8
  decodeBE (HKDF.expand (hmac (beN k d) seed) (ofString "LeanTLS RSA blinding") (k + 16)) % n

/-- `m ^ d mod n` computed on the blinded base `u·m`: `(u·m)^d · t⁻¹` with `t = u^d mod n`.
Both exponentiations run on values the attacker does not know. Unlike the textbook `r^e`
blinding, the unblinding factor is computed, not derived from `e·d ≡ 1`, so equality with the
unblinded result (`blindedPow_eq`) needs no number theory. Costs a second private
exponentiation. If `t` has no inverse (`gcd(u, n) ≠ 1`, negligible) the unblinded value is used. -/
def blindedPow (n d m u : Nat) : Nat :=
  let t := RSA.powModCT u d n
  match modInv t n with
  | some ti => if t * ti % n == 1 then RSA.powModCT (u * m % n) d n * ti % n else RSA.powModCT m d n
  | none => RSA.powModCT m d n

theorem blindedPow_eq (n d m u : Nat) : blindedPow n d m u = RSA.powMod m d n := by
  unfold blindedPow
  simp only [RSA.powModCT_eq_pow, RSA.powMod_eq]
  split
  · split
    · rename_i h
      simp only [beq_iff_eq] at h
      rw [← Nat.pow_mod, Nat.mul_pow]
      exact unblind n _ _ _ h
    · rfl
  · rfl

/-- EMSA-PSS-ENCODE with the given salt, then RSASP1 with private exponent `d` on a blinded
base. `pssSign_eq_ref` proves the signature equals the unblinded `pssSignRef`. -/
def pssSign (n d : Nat) (h : RSA.Hash) (msg salt : ByteArray) : Option ByteArray :=
  (pssEncode n h msg salt).map fun em =>
    beN ((Nat.log2 n + 8) / 8) (blindedPow n d (decodeBE em) (rsaBlind n d (salt ++ em)))

/-- **Blinded RSA signing returns the same signature** as unblinded signing, for all inputs. -/
theorem pssSign_eq_ref (n d : Nat) (h : RSA.Hash) (msg salt : ByteArray) :
    pssSign n d h msg salt = pssSignRef n d h msg salt := by
  simp only [pssSign, pssSignRef, blindedPow_eq]

/-! ## Private keys -/

inductive PrivKey where
  /-- P-256 private scalar `d` and the SEC1 encoding `04 ‖ X ‖ Y` of its public point. -/
  | ec (d : Nat) (pub : ByteArray)
  /-- RSA key: modulus `n`, exponents `e`, `d`, and the primes `p`, `q` (PKCS#1 `prime1/2`). -/
  | rsa (n e d p q : Nat)
  deriving Inhabited

/-- The TLS 1.3 signature scheme a key signs with: `ecdsa_secp256r1_sha256` or
`rsa_pss_rsae_sha256`. -/
def PrivKey.scheme : PrivKey → Nat
  | .ec .. => 0x0403
  | .rsa .. => 0x0804

/-- The public key the private key claims to belong to. -/
def PrivKey.pubKey : PrivKey → X509.PubKey
  | .ec _ q => .ec X509.OID_P256 q
  | .rsa n e .. => .rsa ⟨n, e⟩

/-- The public key that belongs to a private key (kept for callers of the old API). -/
def PrivKey.pub (k : PrivKey) : Option X509.PubKey := some k.pubKey

/-- SEC1 encoding of `d · G` on P-256 (fixed-iteration multiplication: `d` is secret). -/
def ecPub (d : Nat) : Option ByteArray :=
  (EC.P256.toAffine (EC.P256.smulFixed d EC.P256.G)).map fun (x, y) => EC.P256.encodePoint x y

/-- A P-256 key from its scalar alone. -/
def PrivKey.ofScalar (d : Nat) : PrivKey := .ec d ((ecPub d).getD ByteArray.empty)

/-- What a consistent key pair is, as a proposition (checked by `PrivKey.consistent`).
* EC: `1 ≤ d < n`, the stored point decodes and lies on the curve, and it is `d · G`.
* RSA: `n = p · q` with `p, q ≥ 2`, `3 ≤ e < n`, `1 ≤ d < n` and `e · d ≡ 1 (mod λ)` where
  `λ = lcm(p-1, q-1)` (this also covers keys made with `φ(n)`, since `λ ∣ φ(n)`). Primality of
  `p` and `q` is not checked; the load-time self-test signature catches keys that do not work. -/
def PrivKey.KeyOk : PrivKey → Prop
  | .ec d q =>
    1 ≤ d ∧ d < EC.P256.n ∧
    (∃ x y, EC.P256.decodePoint q = some (x, y, 1) ∧ EC.P256.onCurve x y = true) ∧
    (∃ x y, EC.P256.toAffine (EC.P256.smul d EC.P256.G) = some (x, y) ∧ q = EC.P256.encodePoint x y)
  | .rsa n e d p q =>
    2 ≤ p ∧ 2 ≤ q ∧ n = p * q ∧ 3 ≤ e ∧ e < n ∧ 1 ≤ d ∧ d < n ∧
    e * d % Nat.lcm (p - 1) (q - 1) = 1

def rsaKeyOk (n e d p q : Nat) : Bool :=
  2 ≤ p && 2 ≤ q && n == p * q && 3 ≤ e && e < n && 1 ≤ d && d < n &&
    e * d % Nat.lcm (p - 1) (q - 1) == 1

def ecKeyOk (d : Nat) (q : ByteArray) : Bool :=
  1 ≤ d && d < EC.P256.n && (EC.P256.decodePoint q).isSome && ecPub d == some q

/-- Key-pair consistency check (cheap arithmetic, no signing). -/
def PrivKey.consistent : PrivKey → Bool
  | .ec d q => ecKeyOk d q
  | .rsa n e d p q => rsaKeyOk n e d p q

theorem consistent_keyOk (k : PrivKey) (h : k.consistent = true) : k.KeyOk := by
  cases k with
  | rsa n e d p q =>
    simp only [PrivKey.consistent, rsaKeyOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    simp only [PrivKey.KeyOk]
    omega
  | ec d q =>
    simp only [PrivKey.consistent, ecKeyOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      Option.isSome_iff_exists] at h
    obtain ⟨⟨⟨h1, h2⟩, ⟨j, hj⟩⟩, h4⟩ := h
    obtain ⟨x, y, rfl, hon, -, -⟩ := EC.P256.decodePoint_sound q j hj
    refine ⟨h1, h2, ⟨x, y, hj, hon⟩, ?_⟩
    have hlt : d < 2 ^ EC.P256.bits := Nat.lt_trans h2 Nat.lt_log2_self
    unfold ecPub at h4
    rw [EC.P256.smulFixed_eq_smul d _ hlt] at h4
    cases ha : EC.P256.toAffine (EC.P256.smul d EC.P256.G) with
    | none => rw [ha] at h4; cases h4
    | some xy =>
      rw [ha] at h4
      simp only [Option.map_some, Option.some.injEq] at h4
      exact ⟨xy.1, xy.2, rfl, h4.symm⟩

/-- Equality of public keys as a `Bool`. -/
def pubKeyEq : X509.PubKey → X509.PubKey → Bool
  | .ec c1 p1, .ec c2 p2 => c1 == c2 && p1 == p2
  | .rsa a, .rsa b => a == b
  | _, _ => false

theorem pubKeyEq_eq (a b : X509.PubKey) (h : pubKeyEq a b = true) : a = b := by
  cases a <;> cases b <;> simp_all [pubKeyEq]

/-- CertificateVerify signature over `transcriptHash` (RFC 8446 §4.4.3): `(scheme, signature)`.
`salt` is used by RSA-PSS only (32 random bytes). Every signature is checked with the client's
own verifier against `k.pubKey` before it is returned (`certVerify_verifies`); on failure the
result is `none` and the handshake is aborted. -/
def certVerify (k : PrivKey) (transcriptHash salt : ByteArray) : Option (Nat × ByteArray) :=
  let msg := X509.certVerifyContent transcriptHash
  let out := match k with
    | .ec d _ => (ecdsaSign EC.P256 d (SHA256.hash msg)).map fun (r, s) => (0x0403, derSig r s)
    | .rsa n _ d _ _ => (pssSign n d .sha256 msg salt).map fun sig => (0x0804, sig)
  match out with
  | some (sc, sig) =>
    if X509.verifyCertificateVerify k.pubKey sc sig transcriptHash then some (sc, sig) else none
  | none => none

/-- **Every CertificateVerify the server produces passes the LeanTLS's own verifier** under the
key's public half, for every transcript hash and salt. -/
theorem certVerify_verifies (k : PrivKey) (th salt : ByteArray) (sc : Nat) (sig : ByteArray)
    (h : certVerify k th salt = some (sc, sig)) :
    X509.verifyCertificateVerify k.pubKey sc sig th = true := by
  unfold certVerify at h
  simp only at h
  split at h
  · split at h
    · rename_i sc' sig' _ hv
      cases h
      exact hv
    · cases h
  · cases h

/-- Fixed input of the load-time self-test signature. -/
def selfTestHash : ByteArray := SHA256.hash (ofString "LeanTLS private key self-test")
def selfTestSalt : ByteArray := zeros 32

/-- Does the private key belong to this certificate key? The key pair is consistent
(`PrivKey.KeyOk`), its public half equals the certificate's key, and a test CertificateVerify
signature is produced and passes the LeanTLS's own verifier (`matches_sound`). -/
def PrivKey.matches (k : PrivKey) (pub : X509.PubKey) : Bool :=
  k.consistent && pubKeyEq k.pubKey pub && (certVerify k selfTestHash selfTestSalt).isSome

theorem matches_sound (k : PrivKey) (pub : X509.PubKey) (h : k.matches pub = true) :
    k.KeyOk ∧ k.pubKey = pub ∧
      ∃ sc sig, certVerify k selfTestHash selfTestSalt = some (sc, sig) ∧
        X509.verifyCertificateVerify pub sc sig selfTestHash = true := by
  simp only [PrivKey.matches, Bool.and_eq_true, Option.isSome_iff_exists] at h
  obtain ⟨⟨hc, hp⟩, ⟨⟨sc, sig⟩, hs⟩⟩ := h
  have hp := pubKeyEq_eq _ _ hp
  refine ⟨consistent_keyOk k hc, hp, sc, sig, hs, ?_⟩
  rw [← hp]
  exact certVerify_verifies k _ _ sc sig hs

/-- All `-----BEGIN <label>-----` blocks of a PEM file, base64-decoded, in file order; `[]` if
the file is not valid strict PEM (`Pem.parse`, RFC 7468). -/
def pemBlocks (label pem : String) : List ByteArray :=
  (Pem.blocksWith label pem).getD []

/-- A key from the octets of a PKCS#1 `RSAPrivateKey` (RFC 8017 A.1.2), read with the proved DER
decoder (`Der.decRsaPriv`, exactly one DER value). The CRT values are not used. -/
def rsaKeyOfDer (s : List Nat) : Except String PrivKey :=
  match Der.parseWith Der.decRsaPriv s with
  | none => .error "malformed RSA private key (PKCS#1 RSAPrivateKey, RFC 8017 A.1.2, two-prime)"
  | some v =>
    let k : PrivKey := .rsa v.n v.e v.d v.p v.q
    if k.consistent then .ok k
    else .error "inconsistent RSA private key (n ≠ p·q or e·d ≢ 1 mod λ(n))"

/-- A key from the octets of a SEC 1 `ECPrivateKey` (RFC 5915 §3), read with the proved DER
decoder (`Der.decEcPriv`). The private key is the 32-octet big-endian scalar `d` (P-256); the
curve, if given, must be P-256; the public point is computed as `d · G` and, if the key embeds
one, it must be the same (`04 ‖ X ‖ Y`, no unused bits). -/
def ecKeyOfDer (s : List Nat) : Except String PrivKey :=
  match Der.parseWith Der.decEcPriv s with
  | none => .error "malformed EC private key (SEC 1 ECPrivateKey, RFC 5915 §3)"
  | some v =>
    if v.curve ≠ none ∧ v.curve ≠ some Der.oidP256 then
      .error "only P-256 (prime256v1) EC keys are supported"
    else if v.key.length ≠ 32 then .error "EC private key: privateKey must be 32 octets (P-256)"
    else
      let d := Der.valB 256 v.key
      match ecPub d with
      | none => .error "EC private key out of range"
      | some q =>
        if (PrivKey.ec d q).consistent = false then .error "EC private key out of range"
        else if v.pub ≠ none ∧ v.pub ≠ some ⟨0, Der.octets q⟩ then
          .error "EC private key: embedded public key does not match the private scalar"
        else .ok (.ec d q)

/-- PKCS#1 `RSAPrivateKey` (`RSA PRIVATE KEY`). -/
def parseRsa (b : ByteArray) : Except String PrivKey := rsaKeyOfDer (Der.octets b)

/-- SEC 1 `ECPrivateKey` (`EC PRIVATE KEY`). -/
def parseSec1 (b : ByteArray) : Except String PrivKey := ecKeyOfDer (Der.octets b)

/-- PKCS#8 `PrivateKeyInfo` (RFC 5208 / RFC 5958, `PRIVATE KEY`) wrapping an RSA key
(`rsaEncryption`, NULL parameters) or a P-256 key (`id-ecPublicKey`, `secp256r1`). -/
def parsePkcs8 (b : ByteArray) : Except String PrivKey :=
  match Der.parseWith Der.decPkcs8 (Der.octets b) with
  | none => .error "malformed PKCS#8 private key (RFC 5208 / RFC 5958; attributes and publicKey are not supported)"
  | some v =>
    if Der.isRsaAlg v.alg then rsaKeyOfDer v.key
    else if Der.isEcP256Alg v.alg then ecKeyOfDer v.key
    else if v.alg.oid = Der.oidEcPublicKey then .error "only P-256 (prime256v1) EC keys are supported"
    else .error "unsupported private key algorithm"

/-- The key in a PEM block, by label; `none` for a block that is not a private key. -/
def keyOfBlock (lab : List UInt8) (der : ByteArray) : Option (Except String PrivKey) :=
  if lab = "PRIVATE KEY".toUTF8.toList then some (parsePkcs8 der)
  else if lab = "EC PRIVATE KEY".toUTF8.toList then some (parseSec1 der)
  else if lab = "RSA PRIVATE KEY".toUTF8.toList then some (parseRsa der)
  else none

/-- Load a private key from PEM: `PRIVATE KEY` (PKCS#8), `EC PRIVATE KEY` (SEC 1) or
`RSA PRIVATE KEY` (PKCS#1). The file must be valid strict PEM (`Pem.parse`) and hold exactly one
private-key block (other blocks, e.g. certificates, are ignored). Encrypted keys are not
supported. -/
def parsePrivateKeyPem (pem : String) : Except String PrivKey :=
  if pem.contains "ENCRYPTED" then .error "encrypted private keys are not supported"
  else match Pem.parse pem.toUTF8.toList with
    | none => .error "malformed PEM (RFC 7468)"
    | some bs =>
      match bs.filterMap (fun p => keyOfBlock p.1 ⟨p.2.toArray⟩) with
      | [r] => r
      | [] => .error "no private key found in PEM"
      | _ => .error "more than one private key in PEM"

end LeanTLS.Sign
