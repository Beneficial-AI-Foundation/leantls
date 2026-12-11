# Proposed README changes: keys, signatures, side channels (branch `fix/keys`)

Text to merge into `README.md`. Nothing here changes the README itself.

## Replace the warning box

> ⚠ **Research code, not production TLS.** It validates certificate chains against your system's
> root certificates, checks the hostname and the server's CertificateVerify signature. It does not
> check revocation and nobody has audited it. Its big-number arithmetic (`Nat`, backed by GMP) is
> **not constant-time**. The server's secret-key operations are hardened against the largest
> timing leaks (fixed-iteration ECDSA nonce multiplication, blinded nonce inversion, RSA base
> blinding; see "Side channels"), but Lean cannot prove timing properties.

## In "What's proved" → "For all inputs", replace the X25519 line with

- `X25519.clamp_mul8`, `clamp_range`: scalar clamping facts.
- `Spec.KeysProps.ladderXZ_eq_ref`: the X25519 ladder (RFC 7748, arithmetic conditional swaps)
  returns the same projective `(X, Z)` as the textbook Montgomery ladder that branches on each
  scalar bit, with the textbook x-only doubling and differential-addition formulas. Not proved:
  that these formulas are Curve25519's group law; the RFC 7748 vectors cover that.
  `X25519.ladderXZ_schedule`: the ladder runs the same 255 steps for every scalar.

(`ladder_lt` stays in the code but is not a correctness property: it holds for any function that
ends in `% p`.)

## Add to "For all inputs"

- Private keys (`Sign`):
  - `identity_ofPem_matches` (restated): if a certificate/key pair loads, the key is a consistent
    key pair (`PrivKey.KeyOk`: RSA `n = p·q`, `3 ≤ e < n`, `1 ≤ d < n`, `e·d ≡ 1 mod lcm(p−1, q−1)`;
    P-256 `1 ≤ d < n` and the public point is `d·G` and on the curve), its public half is the
    leaf certificate's key, a load-time self-test signature verified, and **every
    CertificateVerify the identity produces passes the client's verifier with the leaf key**.
  - `certVerify_verifies`: the server checks each signature with the client's verifier before
    sending it, so it never sends one a client would reject (and a faulty computation is never
    sent out).
  - Not proved: that signing always succeeds for a valid RSA key (that needs Fermat's little
    theorem and the CRT, which are not in Lean's core library). The load-time self-test checks
    it on one message; primality of `p` and `q` is not checked.
- Side-channel hardening changes nothing functionally:
  - `EC.Curve.smulFixed_eq_smul`: the fixed-iteration scalar multiplication returns exactly the
    same Jacobian point as the variable-time one for every scalar `< 2^bits`.
    `smulFixed_schedule`: it runs one fixed list of `bits` iterations (256 for P-256) for every
    scalar, each one doubling and one addition.
  - `Sign.ecdsaSign_eq_ref`: the hardened ECDSA signer (fixed-iteration `k·G`, blinded `k⁻¹`)
    returns exactly what the old variable-time signer returned, for every key and digest.
  - `Sign.pssSign_eq_ref`, `blindedPow_eq`: blinded RSA-PSS signing returns the same signature as
    unblinded signing.
  - `RSA.powMod_eq`: `powMod b e m = b ^ e % m`.
- Signature verification soundness (`Spec.KeysProps`):
  - `ecdsaVerify_sound`, `EC.Curve.ecdsaVerify_range`: an accepted ECDSA signature has
    `1 ≤ r, s < n` and satisfies `x(u1·G + u2·Q) ≡ r (mod n)` (SEC1 §4.1.4).
  - `verifyDer_sound`, `EC.Curve.decodePoint_sound`: the public key decodes to an affine point on
    the curve.
  - `vp1_sound`, `verifyPkcs1_sound`: an accepted PKCS#1 v1.5 signature has exactly `k` bytes,
    is `< n`, and `s^e mod n` is exactly the EMSA-PKCS1-v1_5 encoding.
  - `verifyPss_sound`: an accepted RSA-PSS signature passes every check of RFC 8017 §9.1.2
    (length, trailer `0xbc`, zero top bits, zero padding then `0x01`, `H = Hash(0⁸ ‖ mHash ‖ salt)`).
  - `ctEq_true_eq`: the constant-flow comparison returns `true` only for equal arrays.

## In "Specs, known-answer cases" add

- `LeanTLS/Spec/Kernel.lean`: SHA-512 and SHA-384 (FIPS 180-4, one- and two-block).
- `LeanTLS/Spec/Server.lean` (kernel): the RFC 6979 vector now runs through the hardened signer;
  keys a broken loader would accept are rejected (private exponent 1, `n ≠ p·q`, EC public point
  not `d·G`, scalar `≥ n`).
- `LeanTLS/Spec/KeysProps.lean` (`native_decide`): OpenSSL-made RSA and P-256 test keys and
  certificates load; the RSA key with one changed byte in `d` (which loaded before this fix) and
  crossed certificate/key pairs are rejected; `smulFixed` computes OpenSSL's public point; an
  RSA-PSS CertificateVerify passes the client's verifier.

## Side channels (new section, replaces "Constant-time field arithmetic" in "Not done yet")

Lean cannot state timing, so these are code changes with functional-equivalence proofs, not
constant-time proofs:

- ECDSA nonce `k·G`: `smulFixed`, 256 iterations for every nonce (before: `log2 k + 1`, so a
  nonce with leading zero bits finished early; that is the leak lattice attacks such as Minerva
  use). Each iteration doubles and adds; while the accumulator is still ∞ the work runs on a dummy
  point; results are selected with arithmetic, not branches.
- ECDSA nonce inverse: computed on `k·b` for a secret `b` derived with HMAC from the private key.
- RSA private exponentiation: runs on the blinded base `u·m` and on `u` (`u` derived with HKDF
  from the private exponent and the per-signature salt), then unblinds with a computed inverse.
  Costs a second private exponentiation per signature.
- Private keys' public points and P-256 ECDH use `smulFixed` too.
- X25519: 255 ladder steps for every scalar (proved), arithmetic conditional swaps.
- Still variable-time: GMP-backed `Nat` arithmetic (operand sizes), `RSA.powMod` (one branch per
  exponent bit; same pattern for every signature with a given key), exceptional-point branches in
  `EC.Curve.double`/`add`, and whatever the compiler does.

## Still not done

- Constant-time arithmetic (fixed-width limbs).
- A proof that valid RSA keys always sign (needs Fermat/CRT); a proof that the ECDSA and X25519
  formulas are the curves' group laws.
