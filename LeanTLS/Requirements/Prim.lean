import LeanTLS.Requirements.Engine
import LeanTLS.Spec.ChaChaProps
import LeanTLS.Spec.HmacProps
import LeanTLS.Spec.X25519Props
import LeanTLS.Spec.ECDHProps
import LeanTLS.Spec.PoolProps
import LeanTLS.Spec.ReadKeys
/-!
# Requirements T76–T79, T84, T85: primitives against their RFCs; rows 156 and 209

Each specification (`LeanTLS/Spec/*Spec.lean`) is written from the RFC text on octet lists and
natural numbers, independently of the implementation; the theorems say the functions the
binaries call compute it for every input. T80–T83 (elliptic-curve group law, P-521 order,
ECDSA and RSA-PSS signing) need Mathlib and are in `LeanTLSMath/Requirements.lean`.
-/
namespace LeanTLS.Requirements
open LeanTLS TLS13 Record Eng Model
open LeanTLS.Spec.ChaChaProps (toL)

/-- **T76 — ChaCha20, Poly1305 and the ChaCha20-Poly1305 AEAD are RFC 8439's (§2.3, §2.4,
§2.5, §2.6, §2.8).** "The ChaCha20 block function … 20 rounds … the original input words are
added to the output words, and the result is serialized by sequencing the words one-by-one in
little-endian order"; "the Poly1305 … r … clamped … a = ((a + n) * r) % p … the 16 low-order
bytes of a + s"; AEAD: "the one-time Poly1305 key is generated … ciphertext … mac_data = AAD ‖
pad16(AAD) ‖ ciphertext ‖ pad16(ciphertext) ‖ num_to_8_le_bytes(AAD.length) ‖
num_to_8_le_bytes(ciphertext.length)". The block, the encryption, the MAC, sealing and opening
(the record layer's `sealMsg`/`openMsg` with a 32-byte key) equal the specification for every
input; opening releases a plaintext exactly when the RFC's decryption does. -/
theorem T76_chacha_poly (key nonce aad m c : ByteArray) (ctr : UInt32) (hk : key.size = 32) :
    toL (ChaCha20.block key ctr nonce) = Spec.ChaCha.block (toL key) ctr.toNat (toL nonce) ∧
    toL (ChaCha20.encrypt key ctr nonce m) =
      Spec.ChaCha.encrypt (toL key) ctr.toNat (toL nonce) (toL m) ∧
    toL (Poly1305.mac key m) = Spec.ChaCha.poly1305 (toL key) (toL m) ∧
    toL (AEAD.sealMsg key nonce aad m) =
      (Spec.ChaCha.aeadEncrypt (toL aad) (toL key) (toL nonce) (toL m)).1 ++
        (Spec.ChaCha.aeadEncrypt (toL aad) (toL key) (toL nonce) (toL m)).2 ∧
    (AEAD.openMsg key nonce aad c).map toL =
      (if c.size < 16 then none else
        Spec.ChaCha.aeadDecrypt (toL aad) (toL key) (toL nonce) ((toL c).take (c.size - 16))
          ((toL c).drop (c.size - 16))) :=
  ⟨Spec.ChaChaProps.block_eq key ctr nonce, Spec.ChaChaProps.encrypt_eq key ctr nonce m,
    Spec.ChaChaProps.mac_eq key m, Spec.ChaChaProps.sealMsg_eq key nonce aad m hk,
    Spec.ChaChaProps.openMsg_eq key nonce aad c hk⟩

/-- **T77 — HMAC, HKDF and the TLS 1.3 key schedule (RFC 2104 §2, RFC 5869 §2.2–2.3,
RFC 9846 §7.1, §7.2, §7.3, §4.5.4).** "H(K XOR opad, H(K XOR ipad, text))"; "PRK =
HMAC-Hash(salt, IKM)"; "T(i) = HMAC-Hash(PRK, T(i−1) ‖ info ‖ i) … OKM = first L octets of T";
"HKDF-Expand-Label(Secret, Label, Context, Length) = HKDF-Expand(Secret, HkdfLabel, Length)";
the key schedule diagram of §7.1 (early secret, Derive-Secret(., "derived", ""), handshake
secret, both handshake traffic secrets, master secret, both application traffic secrets);
"application_traffic_secret_N+1 = HKDF-Expand-Label(application_traffic_secret_N, "traffic
upd", "", Hash.length)"; "[sender]_write_key = HKDF-Expand-Label(Secret, "key", "", key_length)",
"[sender]_write_iv = HKDF-Expand-Label(Secret, "iv", "", iv_length)"; "verify_data =
HMAC(finished_key, Transcript-Hash(Handshake Context, Certificate*, CertificateVerify*))". Each
function the binaries call equals its specification (SHA-256, the hash of both suites). -/
theorem T77_hmac_hkdf (key msg prk info shared chsh master t s : ByteArray) (len n : Nat)
    (hl : len ≤ 255 * 32) (hn : n ≤ 255 * 32) :
    toL (hmac key msg) = Spec.Hmac.hmac (toL key) (toL msg) ∧
    toL (HKDF.extract key msg) = Spec.Hmac.extract (toL key) (toL msg) ∧
    Spec.Hmac.expand (toL prk) (toL info) len = some (toL (HKDF.expand prk info len)) ∧
    Spec.Hmac.secrets (toL shared) (toL chsh) = some
      ⟨toL (HKDF.extract (zeros 32) (zeros 32)), toL (TLS13.handshakeSecrets shared chsh).handshake,
       toL (TLS13.handshakeSecrets shared chsh).clientHs,
       toL (TLS13.handshakeSecrets shared chsh).serverHs,
       toL (TLS13.handshakeSecrets shared chsh).master⟩ ∧
    Spec.Hmac.appSecrets (toL master) (toL t) =
      some (toL (TLS13.appSecrets master t).1, toL (TLS13.appSecrets master t).2) ∧
    Spec.Hmac.nextSecret (toL s) = some (toL (TLS13.nextTrafficSecret s)) ∧
    Spec.Hmac.writeKey (toL s) n = some (toL (TLS13.trafficKeys s n).key) ∧
    Spec.Hmac.writeIV (toL s) = some (toL (TLS13.trafficKeys s n).iv) ∧
    Spec.Hmac.verifyData (toL key) (toL t) = some (toL (TLS13.finishedVerify key t)) :=
  ⟨Spec.HmacProps.hmac_eq key msg, Spec.HmacProps.extract_eq key msg,
    Spec.HmacProps.expand_eq prk info len hl, Spec.HmacProps.handshakeSecrets_eq shared chsh,
    Spec.HmacProps.appSecrets_eq master t, Spec.HmacProps.nextTrafficSecret_eq s,
    (Spec.HmacProps.trafficKeys_eq s n hn).1, (Spec.HmacProps.trafficKeys_eq s n hn).2,
    Spec.HmacProps.finishedVerify_eq key t⟩

/-- **T78 — X25519 is RFC 7748 §5's.** "decodeLittleEndian … decodeUCoordinate … mask the most
significant bit in the final byte … decodeScalar25519: k_list[0] &= 248, k_list[31] &= 127,
k_list[31] |= 64"; the Montgomery ladder of §5 with `cswap`, `a24 = 121665`, and "Return x_2 *
(z_2^(p − 2))", encoded with encodeUCoordinate. `X25519.x25519` (the client's and server's key
share and shared secret) computes it for every 32-byte input and every other input. -/
theorem T78_x25519 (k u : ByteArray) :
    toL (X25519.x25519 k u) = Spec.X25519.x25519 (toL k) (toL u) :=
  Spec.X25519Props.x25519_eq k u

/-- **T79 — ECDHE with secp256r1 (RFC 9846 §7.4.2, §4.3.8.2; SEC 1 §3.2.2.1, §2.3.4).** "the
shared secret is the x-coordinate of the ECDH shared secret elliptic curve point represented as
an octet string … always exactly 32 octets"; "peers MUST validate each other's public value Q by
ensuring that the point is a valid point on the elliptic curve"; the share is the uncompressed
encoding `4 ‖ X ‖ Y`. `EC.p256Shared d peer` returns `z` exactly when `peer` is the uncompressed
encoding of an affine point on the curve (coordinates below `p`) and `z` is the 32-octet
x-coordinate of `d·Q` in the specification (`CurveSpec.smul`), which is not the point at
infinity. -/
theorem T79_ecdh_p256 (d : Nat) (hd : d < CurveSpec.P256.n) (peer z : ByteArray) :
    EC.p256Shared d peer = some z ↔
      ∃ x y : Nat, x < CurveSpec.P256.p ∧ y < CurveSpec.P256.p ∧
        CurveSpec.OnCurve CurveSpec.P256.fa CurveSpec.P256.fb (.aff (Fin.ofNat _ x) (Fin.ofNat _ y)) ∧
        Der.octets peer = 4 :: (Der.padBE 32 x ++ Der.padBE 32 y) ∧
        ∃ X Y : Fin CurveSpec.P256.p,
          CurveSpec.smul CurveSpec.P256.fa d (.aff (Fin.ofNat _ x) (Fin.ofNat _ y)) = .aff X Y ∧
          Der.octets z = Der.padBE 32 X.val :=
  Spec.ECDH.p256Shared_eq d hd peer z

/-- **T79 over the digit code.** The P-256 key share and shared secret the client and server
compute (`keyShare`, with `EC.p256PublicCT` / `EC.p256SharedCT` on fixed-width digits, T86–T92)
are `EC.p256Keygen`'s public point and `EC.p256Shared` with its scalar `d`, which lies in
`[1, n)`; so T79 holds for the functions the binaries run: the shared secret is returned exactly
for a valid uncompressed peer point on the curve, and it is the 32-octet x-coordinate of `d·Q`
in the specification. -/
theorem T79_digits (group : Nat) (hg : group ≠ GROUP_X25519) (rnd peer z : ByteArray) :
    (keyShare group rnd).1 = (EC.p256Keygen rnd).2 ∧
    1 ≤ (EC.p256Keygen rnd).1 ∧ (EC.p256Keygen rnd).1 < CurveSpec.P256.n ∧
    ((keyShare group rnd).2 peer = some z ↔
      ∃ x y : Nat, x < CurveSpec.P256.p ∧ y < CurveSpec.P256.p ∧
        CurveSpec.OnCurve CurveSpec.P256.fa CurveSpec.P256.fb (.aff (Fin.ofNat _ x) (Fin.ofNat _ y)) ∧
        Der.octets peer = 4 :: (Der.padBE 32 x ++ Der.padBE 32 y) ∧
        ∃ X Y : Fin CurveSpec.P256.p,
          CurveSpec.smul CurveSpec.P256.fa (EC.p256Keygen rnd).1 (.aff (Fin.ofNat _ x) (Fin.ofNat _ y)) =
            .aff X Y ∧
          Der.octets z = Der.padBE 32 X.val) := by
  have hd : (EC.p256Keygen rnd).1 < CurveSpec.P256.n := by
    rw [CT.p256Keygen_fst]
    have := Nat.mod_lt (decodeBE rnd) (show 0 < EC.P256.n - 1 by decide)
    have e : CurveSpec.P256.n = EC.P256.n := by decide
    omega
  rw [keyShare_def group rnd hg]
  refine ⟨EC.p256PublicCT_eq rnd, by rw [CT.p256Keygen_fst]; omega, hd, ?_⟩
  dsimp only
  rw [EC.p256SharedCT_eq]
  exact T79_ecdh_p256 _ hd peer z

/-- **T84 — extraneous certificates and any order (RFC 9846 §4.5.2).** "For maximum
compatibility, all implementations SHOULD be prepared to handle potentially extraneous
certificates and arbitrary orderings from any TLS version, with the exception of the end-entity
certificate which MUST be first." Path building (`chainOk`) over the pool of certificates sent
after the leaf succeeds exactly when the pool holds a valid path: if some distinct certificates
of the pool, at any positions `js` and among any others, form a path from the leaf to a trust
anchor (`PathUp`), it accepts (`chainOk_complete`); whatever it accepts is such a path
(`chainOk_sound`). For the sent list, `validate` accepts when the first certificate is a valid
leaf and the next `maxPool` (8) certificates contain such a path, in any order
(`validate_complete`); the leaf is always the first (`validate_ok`, T47). -/
theorem T84_any_order (roots pool : List X509.Cert) (now : Int) (leaf : X509.Cert) :
    (∀ js : List Nat, (∀ j ∈ js, j < pool.length) → js.Nodup →
      X509.PathUp roots now leaf [] leaf 0 (js.map (pool.getD · default)) →
      X509.chainOk roots pool now leaf = true) ∧
    (X509.chainOk roots pool now leaf = true →
      ∃ full : List X509.Cert, full.length ≤ pool.length ∧ (∀ x ∈ full, x ∈ pool) ∧
        X509.PathUp roots now leaf [] leaf 0 full) ∧
    (∀ (chain : List ByteArray) (host : String) (leafDer : ByteArray) (js : List Nat),
      chain.head? = some leafDer → X509.parse leafDer = .ok leaf →
      X509.leafProblem leaf host now = none →
      (∀ j ∈ js, j < (X509.poolOf chain).length) → js.Nodup →
      X509.PathUp roots now leaf [] leaf 0 (js.map ((X509.poolOf chain).getD · default)) →
      X509.validate roots chain host now = .ok leaf) :=
  ⟨fun js hlt hnd hp => X509.chainOk_complete roots pool now leaf js hlt hnd hp,
    X509.chainOk_sound roots pool now leaf,
    fun chain host leafDer js h0 hp hl hlt hnd hpath =>
      X509.validate_complete roots chain host now leafDer leaf h0 hp hl js hlt hnd hpath⟩

/-- **T85 — KeyUpdate before the new keys, over a whole read (§4.7.3).** "Additionally, both
sides MUST enforce that a KeyUpdate with the old key is received before accepting any messages
encrypted with the new key." Over a whole `Conn.read` (`readOp`, any number of records, whatever
it returns), the receiving keys and secret at the end are those at the start moved forward a
whole number of generations (`nextN`, `Dir.next`); within it, `handlePost` moves them exactly
once per message `postHandshake` classifies as a KeyUpdate (`kuCount`, exactly when it returns,
at most when it fails), each such message having been opened under the keys in force (T75); the
data branch, the KeyUpdate answer (`keyUpdateOp`) and failures keep them. -/
theorem T85_read_keys (t : Bool) (ms : Nat) (total : Option Nat) (w w' : World)
    (r : Except String ReadRes) (h : run (readOp t ms total) w = (r, w')) :
    (∃ k, gen w'.st.rd = gen (nextN k w.st.rd)) ∧
    (∀ (n : Nat) (x : World),
      ((run (handlePost t n) x).1 = .ok () →
        (run (handlePost t n) x).2.st.rd = nextN (kuCount t n x.st.hsbuf) x.st.rd) ∧
      ∃ j ≤ kuCount t n x.st.hsbuf, (run (handlePost t n) x).2.st.rd = nextN j x.st.rd) ∧
    (∀ (req : Bool) (x : World), (run (keyUpdateOp req) x).2.st.rd = x.st.rd) :=
  ⟨readOp_gen t ms total w w' r h, handlePost_rd t,
    fun req x => (keyUpdateOp_rd x.st.rd x.st.hsbuf req x ⟨rfl, rfl⟩).1⟩

end LeanTLS.Requirements
