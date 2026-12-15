import LeanTLS.Server
/-!
# Specs for the TLS 1.3 server side

* Signing: the RFC 6979 known-answer vector for ECDSA P-256 / SHA-256 (nonce and signature),
  checked by the kernel, through the side-channel-hardened signer; the DER encoding parses back.
  For all inputs (`Sign.certVerify_verifies`): every CertificateVerify the server makes passes
  the client's own verifier under the key's public half.
* Negotiation (all inputs): the server only ever accepts TLS 1.3, a cipher suite it implements
  that the client offered, a signature scheme the client offered, and a well-formed X25519 or
  P-256 key share the client sent.
* Messages: the client's ClientHello builder parses back with the server's parser, and the
  server's ServerHello parses with the client's parser.
* Identities (all inputs): a loaded identity's private key is a consistent key pair
  (`Sign.PrivKey.KeyOk`: RSA `n = p·q`, `e·d ≡ 1 mod λ(n)`, `d < n`; EC `1 ≤ d < n`, public
  point `= d·G` and on the curve), its public half is the leaf certificate's key, its load-time
  self-test signature verifies, and every CertificateVerify it makes passes the client's
  verifier with the leaf key. Known-answer: the keys a broken loader used to accept are
  rejected.

Kernel only (`decide +kernel`), no `native_decide`. The key-loading vectors that need full
signing are in `LeanTLS.Spec.KeysProps` (`native_decide`).
-/
namespace LeanTLS.Spec
open LeanTLS TLS13

set_option maxRecDepth 100000

/-! ## ECDSA P-256 signing (RFC 6979 §A.2.5, message "sample", SHA-256) -/

def rfc6979Key : Nat := 0xC9AFA9D845BA75166B5C215767B1D6934E50C3DB36E89B127B8A622B120F6721
def sampleHash : ByteArray := SHA256.hash (ofString "sample")

/-! The nonce takes five HMACs. Each is its own lemma with the result as a number, so that the
kernel can drop its caches in between (in one go it needs over 6 GB). -/

/-- HMAC from its two hashes. -/
theorem hmac_of {k m i o : ByteArray} (hk : ¬ k.size > 64)
    (h1 : SHA256.hash (mapBytes (· ^^^ 0x36) (k ++ zeros (64 - k.size)) ++ m) = i)
    (h2 : SHA256.hash (mapBytes (· ^^^ 0x5c) (k ++ zeros (64 - k.size)) ++ i) = o) :
    hmac k m = o := by
  simp only [hmac, if_neg hk, h1, h2]

theorem sampleHash_num : sampleHash =
    beN 32 0xaf2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf := by
  decide +kernel

/-- `V ‖ 00/01 ‖ x ‖ h`, with `V` and the separator byte given as the number `v`. -/
def sampleMsg (v : Nat) : ByteArray :=
  beN 33 v ++ beN 32 rfc6979Key ++ beN 32 0xaf2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf

/-- Step d: `K = HMAC_K(V ‖ 00 ‖ x ‖ h)`. -/
theorem sample_k1 : hmac (beN 32 0x0000000000000000000000000000000000000000000000000000000000000000) (sampleMsg 0x010101010101010101010101010101010101010101010101010101010101010100) =
    beN 32 0x122db1de98dae4dfa33f2da8e98494c80bff807b479fd79261b37e25f267ee58 :=
  hmac_of (i := beN 32 0x7de600d721e39069704f15967eed8c4f1e00e9bafdb16bb09f239acbb172a907) (by rw [beN_size]; decide)
    (by decide +kernel) (by decide +kernel)

/-- Step e: `V = HMAC_K(V)`. -/
theorem sample_v1 : hmac (beN 32 0x122db1de98dae4dfa33f2da8e98494c80bff807b479fd79261b37e25f267ee58) (beN 32 0x0101010101010101010101010101010101010101010101010101010101010101) =
    beN 32 0xc9947803a747fc60c23535fdcc13b5ca566b48221ca67d4964d22daa48275844 :=
  hmac_of (i := beN 32 0x5810dce2b841744cd0013cb2d3d81bdc979fe13216e763a3600810c639dbf845) (by rw [beN_size]; decide)
    (by decide +kernel) (by decide +kernel)

/-- Step f: `K = HMAC_K(V ‖ 01 ‖ x ‖ h)`. -/
theorem sample_k2 : hmac (beN 32 0x122db1de98dae4dfa33f2da8e98494c80bff807b479fd79261b37e25f267ee58) (sampleMsg 0xc9947803a747fc60c23535fdcc13b5ca566b48221ca67d4964d22daa4827584401) =
    beN 32 0xb6d4f98ebae70aa15a2238ade4e20ab323fc1e777d22f0c582d8ef2e6ba73569 :=
  hmac_of (i := beN 32 0x2b43ca9b5a8ea80812fb69ed6f2e557f68d37fe02b40c719136bdae35c556e9b) (by rw [beN_size]; decide)
    (by decide +kernel) (by decide +kernel)

/-- Step g: `V = HMAC_K(V)`. -/
theorem sample_v2 : hmac (beN 32 0xb6d4f98ebae70aa15a2238ade4e20ab323fc1e777d22f0c582d8ef2e6ba73569) (beN 32 0xc9947803a747fc60c23535fdcc13b5ca566b48221ca67d4964d22daa48275844) =
    beN 32 0xbae57fe256de2de806b10635497237e7bae96754582566384c47c6c3416494d1 :=
  hmac_of (i := beN 32 0xb8ce7123cdb8139a680f222b2b83f34a37e7e9afe314f47adc01dfe4924dd505) (by rw [beN_size]; decide)
    (by decide +kernel) (by decide +kernel)

/-- Step h: the candidate, `V = HMAC_K(V)`. -/
theorem sample_v3 : hmac (beN 32 0xb6d4f98ebae70aa15a2238ade4e20ab323fc1e777d22f0c582d8ef2e6ba73569) (beN 32 0xbae57fe256de2de806b10635497237e7bae96754582566384c47c6c3416494d1) =
    beN 32 0xa6e3c57dd01abe90086538398355dd4c3b17aa873382b0f24d6129493d8aad60 :=
  hmac_of (i := beN 32 0xdc07196d32629ce4046d8d73d45aefff136dd10a58f2b7646f44b5521997370c) (by rw [beN_size]; decide)
    (by decide +kernel) (by decide +kernel)

/-- The deterministic nonce is the RFC's `k`. -/
theorem rfc6979_p256_sample_k :
    Sign.rfc6979 EC.P256 rfc6979Key sampleHash =
      some 0xA6E3C57DD01ABE90086538398355DD4C3B17AA873382B0F24D6129493D8AAD60 := by
  have a0 : mapBytes (fun _ => 1) (beN 32 0x0000000000000000000000000000000000000000000000000000000000000000) =
      beN 32 0x0101010101010101010101010101010101010101010101010101010101010101 := by
    decide +kernel
  have a1 : zeros 32 = beN 32 0x0000000000000000000000000000000000000000000000000000000000000000 := by
    decide +kernel
  have a2 : beN 32 (Sign.bits2int EC.P256 (beN 32 0xaf2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf) % EC.P256.n) =
      beN 32 0xaf2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf := by decide +kernel
  have a3 : beN 32 0x0101010101010101010101010101010101010101010101010101010101010101 ++ u8 0 =
      beN 33 0x010101010101010101010101010101010101010101010101010101010101010100 := by decide +kernel
  have a4 : beN 32 0xc9947803a747fc60c23535fdcc13b5ca566b48221ca67d4964d22daa48275844 ++ u8 1 =
      beN 33 0xc9947803a747fc60c23535fdcc13b5ca566b48221ca67d4964d22daa4827584401 := by decide +kernel
  have a5 : EC.P256.len = 32 := rfl
  unfold Sign.rfc6979
  simp only [sampleHash_num, a0, a1, a2, a3, a5]
  rw [show ∀ v, beN 33 v ++ beN 32 rfc6979Key ++ beN 32 0xaf2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf =
      sampleMsg v from fun _ => rfl, sample_k1, sample_v1, a4]
  rw [show ∀ v, beN 33 v ++ beN 32 rfc6979Key ++ beN 32 0xaf2bdbe1aa9b6ec1e2ade1d694f41fc71a831d0268e9891562113d8a62add1bf =
      sampleMsg v from fun _ => rfl, sample_k2, sample_v2]
  simp only [Sign.nonceLoop, Sign.genT, a5, sample_v3]
  decide +kernel

/-- The signature is the RFC's `(r, s)`. -/
theorem ecdsaSign_p256_sample :
    Sign.ecdsaSign EC.P256 rfc6979Key sampleHash =
      some (0xEFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716,
            0xF7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8) := by
  rw [Sign.ecdsaSign_eq_ref, Sign.ecdsaSignRef, rfc6979_p256_sample_k, sampleHash_num]
  decide +kernel

/-- The DER encoding of that signature parses back to `(r, s)`. -/
theorem derSig_parse_sample :
    EC.parseSig (Sign.derSig 0xEFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716
      0xF7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8) =
    some (0xEFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716,
          0xF7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8) := by
  decide +kernel

/-! ## Negotiation (all inputs) -/

/-- **What the server accepts.** If negotiation succeeds, the client offered TLS 1.3, a suite the
server implements (`pickSuite` chooses one, `pickSuite_some`) and the certificate's signature
scheme, and the chosen key share is one the client sent: an X25519 key of 32 bytes or a P-256
point of 65 bytes. -/
theorem negotiate_accept (ch : ClientHello) (scheme g : Nat) (k : ByteArray) (sc : Nat) (alpn : Bool)
    (h : negotiate ch scheme = .accept g k sc alpn) :
    0x0304 ∈ ch.versions ∧ (∃ s, pickSuite ch = some s) ∧ scheme ∈ ch.sigAlgs ∧
    sc = scheme ∧ (g, k) ∈ ch.shares ∧
    ((g = GROUP_X25519 ∧ k.size = 32) ∨ (g = GROUP_SECP256R1 ∧ k.size = 65)) := by
  unfold negotiate at h
  split at h; · cases h
  rename_i h1
  split at h; · cases h
  rename_i h2
  split at h; · cases h
  rename_i h3
  split at h; · cases h
  split at h; · cases h
  have h1 : 0x0304 ∈ ch.versions := by simpa using h1
  have h2 := pickSuite_isSome ch h2
  have h3 : scheme ∈ ch.sigAlgs := by simpa using h3
  split at h
  · rename_i g' k' hf
    simp only [Choice.accept.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    obtain ⟨hm, hs⟩ := findShare_some ch _ _ hf
    exact ⟨h1, h2, h3, rfl, hm, hs⟩
  · split at h <;> cases h

/-- A client that does not offer TLS 1.3 gets `protocol_version` (TLS 1.2 is never spoken). -/
theorem negotiate_tls13_only (ch : ClientHello) (scheme : Nat) (h : 0x0304 ∉ ch.versions) :
    ∃ c, negotiate ch scheme = .alert c ∧ c = 70 := by
  refine ⟨70, ?_, rfl⟩
  unfold negotiate
  simp [h]

/-! ## Messages: each side parses what the other builds -/

def tRandom : ByteArray := mapBytes (fun _ => 7) (zeros 32)
def tSid : ByteArray := mapBytes (fun _ => 9) (zeros 32)
def tPub : ByteArray := mapBytes (fun _ => 5) (zeros 32)

/-- The client's ClientHello, parsed by the server: versions, suites (ChaCha20-Poly1305, then
AES-128-GCM), key share, ALPN; the server picks ChaCha20-Poly1305. -/
theorem clientHello_roundtrip :
    (Parser.run parseClientHello (clientHelloBody tRandom tSid (GROUP_X25519, tPub) "a.b")).toOption.map
      (fun ch => (ch.versions, ch.suites, ch.shares.map (·.1), ch.groups, ch.alpn == [http11],
                  ch.sessionId == tSid)) =
    some ([0x0304], [TLS_CHACHA20_POLY1305_SHA256, TLS_AES_128_GCM_SHA256], [GROUP_X25519],
          [GROUP_X25519, GROUP_SECP256R1], true, true) := by
  decide +kernel

/-- The server picks ChaCha20-Poly1305 from that ClientHello. -/
theorem clientHello_pick :
    (Parser.run parseClientHello (clientHelloBody tRandom tSid (GROUP_X25519, tPub) "a.b")).toOption.map
      pickSuite = some (some TLS_CHACHA20_POLY1305_SHA256) := by
  decide +kernel

/-- A client configured to offer only AES-128-GCM: the server picks it. -/
theorem clientHello_aes_only :
    (Parser.run parseClientHello (clientHelloBody tRandom tSid (GROUP_X25519, tPub) "a.b" none
        (offeredSuites [TLS_AES_128_GCM_SHA256]))).toOption.map
      (fun ch => (ch.suites, pickSuite ch)) =
    some ([TLS_AES_128_GCM_SHA256], some TLS_AES_128_GCM_SHA256) := by
  decide +kernel

/-- The server's ServerHello, parsed by the client: TLS 1.3, the suite, the key share. -/
theorem serverHello_roundtrip :
    ∀ suite ∈ supportedSuites,
    (Parser.run parseServerHello (serverHelloBody tRandom tSid GROUP_X25519 tPub suite)).toOption.map
      (fun sh => (sh.version, sh.cipherSuite, sh.keyShareGroup, sh.keyShare == tPub, sh.isHRR)) =
    some (0x0304, suite, GROUP_X25519, true, false) := by
  decide +kernel

/-! ## Identities (all inputs) -/

/-- **A loaded certificate/key pair belongs together.** If `ofPem` succeeds, the private key is a
consistent key pair (`KeyOk`), its public half is exactly the leaf certificate's key, the
load-time self-test signature was made and passes LeanTLS's own verifier with the leaf key, and
every CertificateVerify signature the identity ever produces (any transcript, any salt) passes
LeanTLS's own verifier with the leaf key. -/
theorem identity_ofPem_matches (certPem keyPem : String) (i : Server.Identity)
    (h : Server.Identity.ofPem certPem keyPem = .ok i) :
    ∃ der leaf, i.chain.head? = some der ∧ X509.parse der = .ok leaf ∧
      i.key.pubKey = leaf.key ∧ i.key.KeyOk ∧
      (∃ sc sig, Sign.certVerify i.key Sign.selfTestHash Sign.selfTestSalt = some (sc, sig) ∧
        X509.verifyCertificateVerify leaf.key sc sig Sign.selfTestHash = true) ∧
      ∀ th salt sc sig, Sign.certVerify i.key th salt = some (sc, sig) →
        X509.verifyCertificateVerify leaf.key sc sig th = true := by
  unfold Server.Identity.ofPem at h
  simp only at h
  split at h
  · cases h
  · rename_i der hd
    split at h
    · cases h
    · rename_i leaf hl
      split at h
      · cases h
      · split at h
        · rename_i hm
          cases h
          obtain ⟨hok, hpub, sc, sig, hs, hv⟩ := Sign.matches_sound _ _ hm
          refine ⟨der, leaf, hd, hl, hpub, hok, ⟨sc, sig, hs, hv⟩, ?_⟩
          intro th salt sc' sig' hc
          rw [← hpub]
          exact Sign.certVerify_verifies _ th salt sc' sig' hc
        · cases h

/-- The review's counterexample: an RSA key with private exponent 1 used to "match" its public
key `(3233, 17)`. It is rejected now (`17 · 1 ≢ 1 mod lcm(60, 52)`). -/
theorem matches_rejects_bad_exponent :
    (Sign.PrivKey.rsa 3233 17 1 61 53).matches (.rsa ⟨3233, 17⟩) = false := by
  decide +kernel

/-- A modulus that is not `p · q` is rejected. -/
theorem matches_rejects_bad_primes :
    (Sign.PrivKey.rsa 3233 17 2753 61 59).matches (.rsa ⟨3233, 17⟩) = false := by
  decide +kernel

/-- An EC key whose stored public point is not `d · G` is rejected, even when that point is the
certificate's: the RFC 6979 key with the public point of the scalar 1 (the base point). -/
theorem matches_rejects_wrong_point :
    (Sign.PrivKey.ec (beN 32 rfc6979Key) (EC.P256.encodePoint EC.P256.gx EC.P256.gy)).matches
      (.ec X509.OID_P256 (EC.P256.encodePoint EC.P256.gx EC.P256.gy)) = false := by
  simp only [Sign.PrivKey.matches, Sign.PrivKey.consistent, Sign.ecKeyOk_eq, Sign.ecPub_eq]
  decide +kernel

/-- An EC scalar `≥ n` is rejected. -/
theorem matches_rejects_big_scalar :
    (Sign.PrivKey.ec (beN 32 EC.P256.n) (EC.P256.encodePoint EC.P256.gx EC.P256.gy)).matches
      (.ec X509.OID_P256 (EC.P256.encodePoint EC.P256.gx EC.P256.gy)) = false := by
  simp only [Sign.PrivKey.matches, Sign.PrivKey.consistent, Sign.ecKeyOk_eq]
  decide +kernel

end LeanTLS.Spec
