import LeanTLS.Spec.HmacSpec
import LeanTLS.KeySchedule
import LeanTLS.Spec.SHA2Props
import LeanTLS.Spec.ChaChaProps
/-!
# HMAC, HKDF and the TLS 1.3 key schedule compute RFC 2104, RFC 5869 and RFC 8446 §7

For every input (`toL` reads a byte array as an octet string):
* `hmac_eq`: `LeanTLS.hmac` is RFC 2104 HMAC over FIPS 180-4 SHA-256;
* `extract_eq`, `expand_eq`: `HKDF.extract` / `HKDF.expand` are RFC 5869's (for every output
  length the RFC allows, `≤ 255·HashLen`);
* `hkdfLabel_eq`, `expandLabel_eq`, `deriveSecret_eq`: §7.1's `HkdfLabel`, HKDF-Expand-Label and
  Derive-Secret;
* `handshakeSecrets_eq`, `appSecrets_eq`, `nextTrafficSecret_eq`, `trafficKeys_eq`,
  `finishedVerify_eq`: the secret ladder of §7.1, §7.2's KeyUpdate secret, §7.3's traffic key
  and IV, and §4.4.4's `verify_data`.
-/
namespace LeanTLS.Spec.HmacProps
open LeanTLS LeanTLS.Spec.Hmac
open LeanTLS.Spec.ChaChaProps (toL toL_append toL_extract toUInt8_mod)

theorem toL_hash (m : ByteArray) : toL (SHA256.hash m) = H (toL m) := by
  rw [SHA2Props.sha256_bytes]; simp [toL, H]

theorem toL_zeros (n : Nat) : toL (zeros n) = List.replicate n 0 := by simp [toL, zeros]

theorem toL_mapBytes (f : UInt8 → UInt8) (b : ByteArray) : toL (mapBytes f b) = (toL b).map f := by
  simp [toL, mapBytes]

theorem toL_length (b : ByteArray) : (toL b).length = b.size := by simp [toL]

theorem zipWith_replicate (l : Octets) (c : UInt8) :
    List.zipWith (· ^^^ ·) l (List.replicate l.length c) = l.map (· ^^^ c) := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.replicate_succ, ih]

/-! ## HMAC -/

/-- **RFC 2104: `LeanTLS.hmac` is HMAC-SHA-256**, for every key and message. -/
theorem hmac_eq (key msg : ByteArray) : toL (hmac key msg) = Hmac.hmac (toL key) (toL msg) := by
  have hH : (H (toL key)).length = 32 := by rw [← toL_hash, toL_length, SHA256.hash_size]
  have hK : toL ((if key.size > 64 then SHA256.hash key else key) ++
      zeros (64 - (if key.size > 64 then SHA256.hash key else key).size)) = paddedKey (toL key) := by
    unfold paddedKey B
    simp only [toL_append, toL_zeros, toL_length]
    by_cases h : key.size > 64
    · simp only [h, if_true, toL_hash, SHA256.hash_size, hH]
    · simp only [h, if_false, toL_length]
  have hlen : (paddedKey (toL key)).length = 64 := by
    rw [← hK, toL_length, ByteArray.size_append, zeros_size]
    split <;> simp_all <;> omega
  unfold LeanTLS.hmac Hmac.hmac
  simp only []
  rw [toL_hash, toL_append, toL_mapBytes, hK, toL_hash, toL_append, toL_mapBytes, hK]
  unfold xorS opad ipad B
  rw [← hlen, zipWith_replicate, zipWith_replicate]

/-! ## HKDF -/

theorem extract_eq (salt ikm : ByteArray) :
    toL (HKDF.extract salt ikm) = Hmac.extract (toL salt) (toL ikm) := hmac_eq salt ikm

theorem toL_u8 (x : Nat) : toL (u8 x) = [x.toUInt8] := rfl

theorem blocks_eq (prk info : ByteArray) : ∀ (n i : Nat) (prev acc : ByteArray),
    toL prev = T (toL prk) (toL info) i →
    toL (HKDF.blocks prk info n (i + 1) prev acc) =
      toL acc ++ (List.range n).flatMap fun j => T (toL prk) (toL info) (i + 1 + j)
  | 0, _, _, _, _ => by simp [HKDF.blocks]
  | n + 1, i, prev, acc, hp => by
    have ht : toL (hmac prk (prev ++ info ++ u8 (i + 1))) = T (toL prk) (toL info) (i + 1) := by
      rw [hmac_eq, toL_append, toL_append, hp, toL_u8]; rfl
    simp only [HKDF.blocks]
    rw [blocks_eq prk info n (i + 1) _ _ ht, toL_append, ht, List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map, List.append_assoc, Nat.add_zero]
    congr 2
    exact congrArg (fun f => List.flatMap f (List.range n))
      (funext fun j => by simp only [Nat.succ_eq_add_one]; congr 1; omega)

/-- **RFC 5869 §2.3: `HKDF.expand` is HKDF-Expand** for every output length the RFC allows. -/
theorem expand_eq (prk info : ByteArray) (len : Nat) (h : len ≤ 255 * 32) :
    Hmac.expand (toL prk) (toL info) len = some (toL (HKDF.expand prk info len)) := by
  unfold Hmac.expand HKDF.expand L
  rw [if_neg (by omega), toL_extract, blocks_eq prk info _ 0 _ _ rfl]
  simp only [Nat.sub_zero, List.drop_zero]
  congr 2
  exact congrArg (fun f => List.flatMap f _) (funext fun j => by rw [Nat.add_comm])

/-! ## RFC 8446 §7.1 -/

theorem toL_ofString (s : String) : toL (ofString s) = ascii s := rfl

theorem hkdfLabel_eq (len : Nat) (label : String) (ctx : ByteArray) :
    toL (TLS13.hkdfLabel len label ctx) = Hmac.hkdfLabel len label (toL ctx) := by
  unfold TLS13.hkdfLabel Hmac.hkdfLabel uint16 vec8
  have h1 : toL (be16 len) = [(len / 256 % 256).toUInt8, (len % 256).toUInt8] := by
    simp [toL, be16, toUInt8_mod]
  have e : toL (ofString ("tls13 " ++ label)) = ascii "tls13 " ++ ascii label := by
    rw [show ofString ("tls13 " ++ label) = ofString "tls13 " ++ ofString label from rfl, toL_append]
    rfl
  have es : (ofString ("tls13 " ++ label)).size = (ascii "tls13 " ++ ascii label).length := by
    rw [← e, toL_length]
  rw [toL_append, toL_append, toL_append, toL_append, h1, toL_u8, toL_u8, e, es, toUInt8_mod,
    toUInt8_mod, toL_length]
  simp only [toUInt8_mod, List.append_assoc, List.cons_append, List.singleton_append, List.nil_append]

/-- **§7.1: `TLS13.expandLabel` is HKDF-Expand-Label** (`length ≤ 255·32`, as RFC 5869
requires). -/
theorem expandLabel_eq (secret : ByteArray) (label : String) (ctx : ByteArray) (len : Nat)
    (h : len ≤ 255 * 32) :
    Hmac.expandLabel (toL secret) label (toL ctx) len = some (toL (TLS13.expandLabel secret label ctx len)) := by
  unfold Hmac.expandLabel TLS13.expandLabel
  rw [← hkdfLabel_eq, expand_eq _ _ _ h]

/-- **§7.1: `TLS13.deriveSecret` is Derive-Secret** with SHA-256 as the transcript hash. -/
theorem deriveSecret_eq (secret : ByteArray) (label : String) (msgs : ByteArray) :
    Hmac.deriveSecret (toL secret) label (toL msgs) = some (toL (TLS13.deriveSecret secret label msgs)) := by
  unfold Hmac.deriveSecret TLS13.deriveSecret transcriptHash
  rw [← toL_hash, expandLabel_eq _ _ _ _ (by unfold L; omega)]
  rfl

theorem toL_zero : toL (zeros 32) = zero := by unfold zero L; rw [toL_zeros]

/-- The ladder with "0" and the early secret as variables. -/
theorem ladder_eq (Z E shared chsh : ByteArray) :
    ladder (toL Z) (toL E) (toL shared) (toL chsh) = some
      ⟨toL E,
       toL (HKDF.extract (TLS13.deriveSecret E "derived" ByteArray.empty) shared),
       toL (TLS13.deriveSecret (HKDF.extract (TLS13.deriveSecret E "derived"
         ByteArray.empty) shared) "c hs traffic" chsh),
       toL (TLS13.deriveSecret (HKDF.extract (TLS13.deriveSecret E "derived"
         ByteArray.empty) shared) "s hs traffic" chsh),
       toL (HKDF.extract (TLS13.deriveSecret (HKDF.extract (TLS13.deriveSecret E
         "derived" ByteArray.empty) shared) "derived" ByteArray.empty) Z)⟩ := by
  unfold ladder
  have e0 : ([] : Octets) = toL ByteArray.empty := rfl
  rw [e0, deriveSecret_eq, Option.bind_eq_bind, Option.bind_some, ← extract_eq]
  dsimp only
  rw [deriveSecret_eq, Option.bind_some, deriveSecret_eq, Option.bind_some, deriveSecret_eq,
    Option.bind_some, ← extract_eq, Option.pure_def]

/-- **§7.1: the handshake secrets the code derives are the RFC's ladder**: early secret,
handshake secret, both handshake traffic secrets and the master secret, for every (EC)DHE output
and transcript. -/
theorem handshakeSecrets_eq (shared chsh : ByteArray) :
    secrets (toL shared) (toL chsh) = some
      ⟨toL (HKDF.extract (zeros 32) (zeros 32)), toL (TLS13.handshakeSecrets shared chsh).handshake,
       toL (TLS13.handshakeSecrets shared chsh).clientHs,
       toL (TLS13.handshakeSecrets shared chsh).serverHs,
       toL (TLS13.handshakeSecrets shared chsh).master⟩ := by
  have h1 : (TLS13.handshakeSecrets shared chsh).handshake = HKDF.extract (TLS13.deriveSecret
      (HKDF.extract (zeros 32) (zeros 32)) "derived" ByteArray.empty) shared := rfl
  have h2 : (TLS13.handshakeSecrets shared chsh).clientHs = TLS13.deriveSecret (HKDF.extract
      (TLS13.deriveSecret (HKDF.extract (zeros 32) (zeros 32)) "derived" ByteArray.empty) shared)
      "c hs traffic" chsh := rfl
  have h3 : (TLS13.handshakeSecrets shared chsh).serverHs = TLS13.deriveSecret (HKDF.extract
      (TLS13.deriveSecret (HKDF.extract (zeros 32) (zeros 32)) "derived" ByteArray.empty) shared)
      "s hs traffic" chsh := rfl
  have h4 : (TLS13.handshakeSecrets shared chsh).master = HKDF.extract (TLS13.deriveSecret
      (HKDF.extract (TLS13.deriveSecret (HKDF.extract (zeros 32) (zeros 32)) "derived"
      ByteArray.empty) shared) "derived" ByteArray.empty) (zeros 32) := rfl
  rw [h1, h2, h3, h4]
  unfold secrets
  rw [← toL_zero, ← extract_eq]
  exact ladder_eq _ _ _ _

/-- **§7.1: the application traffic secrets.** -/
theorem appSecrets_eq (master t : ByteArray) :
    Hmac.appSecrets (toL master) (toL t) =
      some (toL (TLS13.appSecrets master t).1, toL (TLS13.appSecrets master t).2) := by
  unfold Hmac.appSecrets TLS13.appSecrets
  rw [deriveSecret_eq, deriveSecret_eq]
  rfl

/-- **§7.2: the next application traffic secret (KeyUpdate).** -/
theorem nextTrafficSecret_eq (s : ByteArray) :
    nextSecret (toL s) = some (toL (TLS13.nextTrafficSecret s)) := by
  unfold nextSecret TLS13.nextTrafficSecret
  rw [← expandLabel_eq _ _ _ _ (by omega)]
  rfl

/-- **§7.3: the traffic key and IV** (any key length the RFC allows; the code uses 16 and 32). -/
theorem trafficKeys_eq (s : ByteArray) (n : Nat) (hn : n ≤ 255 * 32) :
    writeKey (toL s) n = some (toL (TLS13.trafficKeys s n).key) ∧
    writeIV (toL s) = some (toL (TLS13.trafficKeys s n).iv) := by
  unfold writeKey writeIV TLS13.trafficKeys
  have e0 : ([] : Octets) = toL ByteArray.empty := rfl
  rw [e0, expandLabel_eq _ _ _ _ hn, expandLabel_eq _ _ _ _ (by omega)]
  exact ⟨rfl, rfl⟩

/-- **§4.4.4: `verify_data`** = HMAC(finished_key, Transcript-Hash(...)). -/
theorem finishedVerify_eq (baseKey t : ByteArray) :
    verifyData (toL baseKey) (toL t) = some (toL (TLS13.finishedVerify baseKey t)) := by
  unfold verifyData TLS13.finishedVerify transcriptHash
  rw [← toL_hash]
  have e0 : ([] : Octets) = toL ByteArray.empty := rfl
  rw [e0, expandLabel_eq _ _ _ _ (by unfold L; omega)]
  simp only [Option.bind_eq_bind, Option.bind_some, hmac_eq]
  rfl

end LeanTLS.Spec.HmacProps
