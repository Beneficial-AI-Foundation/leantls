import LeanTLS.Client
import LeanTLS.Spec.RFC8448
import LeanTLS.Spec.Defs.Prims
import LeanTLS.Spec.KernelEval
/-!
# Known-answer tests: AES-128 (FIPS 197), AES-128-GCM (SP 800-38D), and TLS_AES_128_GCM_SHA256
# records (RFC 8448 §3)

* FIPS 197 Appendix A.1 (last key-schedule word), Appendix B and Appendix C.1 (AES-128 block
  cipher) and the McGrew–Viega GCM test cases 1–6 for AES-128 (the vectors of "The Galois/Counter Mode of Operation (GCM)", also used by
  NIST's GCM validation): checked by the kernel (`decide +kernel`), so they rely on nothing beyond
  Lean's kernel. They are statements about the specification functions (`AES.sbox` as
  `affine ∘ ginv`, `GCM.gfmul` as Algorithm 1), not the compiled fast paths; the proofs first
  rewrite them to the equal functions over numbers of `LeanTLS.Spec.KernelEval`, which the kernel
  evaluates in a tenth of the memory. Test case 4 through `AEAD.sealMsg`
  / `AEAD.openMsg` uses `native_decide`.
* RFC 8448 §3: the protected records of the "Simple 1-RTT Handshake" trace, which negotiates
  TLS_AES_128_GCM_SHA256 — the server's encrypted handshake flight, the client Finished, both
  sides' application data and close_notify alerts — reproduced byte for byte by `sealRecord` /
  `Dir.seal` from the traffic secrets, through the key schedule (`trafficKeys … 16`). These use
  `native_decide` (they trust Lean's compiler, and so also exercise the `@[csimp]` fast paths).
-/
namespace LeanTLS.Spec.AESGCM
open LeanTLS LeanTLS.TLS13 LeanTLS.Spec.RFC8448 LeanTLS.Spec.KernelEval

/-! ## FIPS 197 -/

/-- FIPS 197 §5.1.1: `SubBytes({53}) = {ed}`, and `{00}` maps to `{63}`. -/
theorem sbox_examples : AES.sbox 0x53 = 0xed ∧ AES.sbox 0x00 = 0x63 := by decide +kernel

/-- FIPS 197 Appendix A.1: the last word of the AES-128 key schedule for key
    `2b7e1516 28aed2a6 abf71588 09cf4f3c` is `w[43] = b6630ca6`. -/
theorem keyExpansion_appA :
    (AES.keyExpansion (ofHex "2b7e151628aed2a6abf7158809cf4f3c")).extract 172 176 =
      ofHex "b6630ca6" := by
  rw [keyExpansion_eq _ (by decide +kernel)]
  decide +kernel

/-- FIPS 197 Appendix B: the cipher example. -/
theorem aes128_appB :
    AES.encrypt (ofHex "2b7e151628aed2a6abf7158809cf4f3c") (ofHex "3243f6a8885a308d313198a2e0370734") =
      ofHex "3925841d02dc09fbdc118597196a0b32" := by
  rw [AES.encrypt, keyExpansion_eq _ (by decide +kernel), cipherT_eq]
  decide +kernel

/-- FIPS 197 Appendix C.1: AES-128. -/
theorem aes128_appC1 :
    AES.encrypt (ofHex "000102030405060708090a0b0c0d0e0f") (ofHex "00112233445566778899aabbccddeeff") =
      ofHex "69c4e0d86a7b0430d8cdb78070b4c55a" := by
  rw [AES.encrypt, keyExpansion_eq _ (by decide +kernel), cipherT_eq]
  decide +kernel

/-! ## GCM (McGrew–Viega test cases 1–6, AES-128) -/

/-! The key, the plaintexts, the additional data and the expected ciphertexts as numbers, read from
their hexadecimal digits once each. -/

theorem k3_num : k3 = beN 16 0xfeffe9928665731c6d6a8f9467308308 := by decide +kernel

theorem p3_num : p3 = beN 64 (0xd9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72 * 2 ^ 256 +
    0x1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b391aafd255) := by decide +kernel

theorem p4_num : p4 = beN 60 (0xd9313225f88406e5a55909c5aff5269a86a7a9531534f7da2e4c303d8a318a72 * 2 ^ 224 +
    0x1c3c0c95956809532fcf0e2449a6b525b16aedf5aa0de657ba637b39) := by
  rw [p4, p3_num]; decide +kernel

theorem a4_num : a4 = beN 20 0xfeedfacedeadbeeffeedfacedeadbeefabaddad2 := by decide +kernel

/-- Test case 1: empty plaintext, zero key and IV. -/
theorem gcm_tc1 :
    GCM.encrypt (zeros 16) (zeros 12) ByteArray.empty ByteArray.empty =
      (ByteArray.empty, ofHex "58e2fccefa7e3061367f1d57a4e7455a") := by
  rw [encrypt_eq _ _ _ _ (by decide +kernel)]
  decide +kernel

/-- Test case 2: one zero block. -/
theorem gcm_tc2 :
    GCM.encrypt (zeros 16) (zeros 12) ByteArray.empty (zeros 16) =
      (ofHex "0388dace60b6a392f328c2b971b2fe78", ofHex "ab6e47d42cec13bdf53a67b21257bddf") := by
  rw [encrypt_eq _ _ _ _ (by decide +kernel)]
  decide +kernel

theorem tc3_num : ofHex ("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e" ++
              "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091473f5985") =
    beN 64 (0x42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e * 2 ^ 256 +
      0x21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091473f5985) := by
  decide +kernel

/-- Test case 3: four blocks, no additional data. -/
theorem gcm_tc3 :
    GCM.encrypt k3 (ofHex "cafebabefacedbaddecaf888") ByteArray.empty p3 =
      (ofHex ("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e" ++
              "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091473f5985"),
       ofHex "4d5c2af327cd64a62cf35abd2ba6fab4") := by
  rw [tc3_num, k3_num, p3_num, encrypt_eq _ _ _ _ (beN_size _ _)]
  decide +kernel

theorem tc4_num : ofHex ("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e" ++
              "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091") =
    beN 60 (0x42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e * 2 ^ 224 +
      0x21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091) := by
  decide +kernel

/-- Test case 4: partial last block and 20 bytes of additional data. -/
theorem gcm_tc4 :
    GCM.encrypt k3 (ofHex "cafebabefacedbaddecaf888") a4 p4 =
      (ofHex ("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e" ++
              "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091"),
       ofHex "5bc94fbc3221a5db94fae95ae7121a47") := by
  rw [tc4_num, k3_num, a4_num, p4_num, encrypt_eq _ _ _ _ (beN_size _ _)]
  decide +kernel

theorem tc5_num : ofHex ("61353b4c2806934a777ff51fa22a4755699b2a714fcdc6f83766e5f97b6c7423" ++
              "73806900e49f24b22b097544d4896b424989b5e1ebac0f07c23f4598") =
    beN 60 (0x61353b4c2806934a777ff51fa22a4755699b2a714fcdc6f83766e5f97b6c7423 * 2 ^ 224 +
      0x73806900e49f24b22b097544d4896b424989b5e1ebac0f07c23f4598) := by
  decide +kernel

/-- Test case 5: 64-bit IV (J0 through GHASH). -/
theorem gcm_tc5 :
    GCM.encrypt k3 (ofHex "cafebabefacedbad") a4 p4 =
      (ofHex ("61353b4c2806934a777ff51fa22a4755699b2a714fcdc6f83766e5f97b6c7423" ++
              "73806900e49f24b22b097544d4896b424989b5e1ebac0f07c23f4598"),
       ofHex "3612d2e79e3b0785561be14aaca2fccb") := by
  rw [tc5_num, k3_num, a4_num, p4_num, encrypt_eq _ _ _ _ (beN_size _ _)]
  decide +kernel

theorem tc6_num : ofHex ("8ce24998625615b603a033aca13fb894be9112a5c3a211a8ba262a3cca7e2ca7" ++
              "01e4a9a4fba43c90ccdcb281d48c7c6fd62875d2aca417034c34aee5") =
    beN 60 (0x8ce24998625615b603a033aca13fb894be9112a5c3a211a8ba262a3cca7e2ca7 * 2 ^ 224 +
      0x01e4a9a4fba43c90ccdcb281d48c7c6fd62875d2aca417034c34aee5) := by
  decide +kernel

theorem tc6_iv_num : ofHex ("9313225df88406e555909c5aff5269aa6a7a9538534f7da1e4c303d2a318a728" ++
        "c3c0c95156809539fcf0e2429a6b525416aedbf5a0de6a57a637b39b") =
    beN 60 (0x9313225df88406e555909c5aff5269aa6a7a9538534f7da1e4c303d2a318a728 * 2 ^ 224 +
      0xc3c0c95156809539fcf0e2429a6b525416aedbf5a0de6a57a637b39b) := by
  decide +kernel

/-- Test case 6: 480-bit IV. -/
theorem gcm_tc6 :
    GCM.encrypt k3 (ofHex ("9313225df88406e555909c5aff5269aa6a7a9538534f7da1e4c303d2a318a728" ++
        "c3c0c95156809539fcf0e2429a6b525416aedbf5a0de6a57a637b39b")) a4 p4 =
      (ofHex ("8ce24998625615b603a033aca13fb894be9112a5c3a211a8ba262a3cca7e2ca7" ++
              "01e4a9a4fba43c90ccdcb281d48c7c6fd62875d2aca417034c34aee5"),
       ofHex "619cc5aefffe0bfa462af43c1699d050") := by
  rw [tc6_num, tc6_iv_num, k3_num, a4_num, p4_num, encrypt_eq _ _ _ _ (beN_size _ _)]
  decide +kernel

/-- Test case 4 through the record layer's AEAD (`AEAD.sealMsg` with a 16-byte key), and a
    flipped tag bit makes `AEAD.openMsg` refuse (`native_decide`). -/
theorem aead_gcm_tc4 :
    AEAD.sealMsg k3 (ofHex "cafebabefacedbaddecaf888") a4 p4 =
      ofHex ("42831ec2217774244b7221b784d0d49ce3aa212f2c02a4e035c17e2329aca12e" ++
             "21d514b25466931c7d8f6a5aac84aa051ba30b396a0aac973d58e091" ++
             "5bc94fbc3221a5db94fae95ae7121a47") ∧
    (let c := AEAD.sealMsg k3 (ofHex "cafebabefacedbaddecaf888") a4 p4
     AEAD.openMsg k3 (ofHex "cafebabefacedbaddecaf888") a4 (c.set! 75 (c.get! 75 ^^^ 1)) = none) := by
  native_decide

/-! ## RFC 8448 §3: TLS_AES_128_GCM_SHA256 records -/

/-- 00 01 02 … 31, the application data both sides send. -/
def appPayload : ByteArray := ⟨Array.ofFn (n := 50) fun i => i.val.toUInt8⟩

/-- The server's encrypted flight (EncryptedExtensions, Certificate, CertificateVerify, Finished)
    as one record, sequence number 0 under the server handshake key. -/
def serverFlightRecord : ByteArray := ofHex (
    "17030302a2d1ff334a56f5bff6594a07cc87b580233f500f45e489e7f33af35edf7869fcf40aa40aa2b8ea73f848a7ca" ++
    "07612ef9f945cb960b4068905123ea78b111b429ba9191cd05d2a389280f526134aadc7fc78c4b729df828b5ecf7b13b" ++
    "d9aefb0e57f271585b8ea9bb355c7c79020716cfb9b1183ef3ab20e37d57a6b9d7477609aee6e122a4cf51427325250c" ++
    "7d0e509289444c9b3a648f1d71035d2ed65b0e3cdd0cbae8bf2d0b227812cbb360987255cc744110c453baa4fcd61092" ++
    "8d809810e4b7ed1a8fd991f06aa6248204797e36a6a73b70a2559c09ead686945ba246ab66e5edd8044b4c6de3fcf2a8" ++
    "9441ac66272fd8fb330ef8190579b3684596c960bd596eea520a56a8d650f563aad27409960dca63d3e688611ea5e22f" ++
    "4415cf9538d51a200c27034272968a264ed6540c84838d89f72c24461aad6d26f59ecaba9acbbb317b66d902f4f292a3" ++
    "6ac1b639c637ce343117b659622245317b49eeda0c6258f100d7d961ffb138647e92ea330faeea6dfa31c7a84dc3bd7e" ++
    "1b7a6c7178af36879018e3f252107f243d243dc7339d5684c8b0378bf30244da8c87c843f5e56eb4c5e8280a2b48052c" ++
    "f93b16499a66db7cca71e4599426f7d461e66f99882bd89fc50800becca62d6c74116dbd2972fda1fa80f85df881edbe" ++
    "5a37668936b335583b599186dc5c6918a396fa48a181d6b6fa4f9d62d513afbb992f2b992f67f8afe67f76913fa388cb" ++
    "5630c8ca01e0c65d11c66a1e2ac4c85977b7c7a6999bbf10dc35ae69f5515614636c0b9b68c19ed2e31c0b3b66763038" ++
    "ebba42f3b38edc0399f3a9f23faa63978c317fc9fa66a73f60f0504de93b5b845e275592c12335ee340bbc4fddd50278" ++
    "4016e4b3be7ef04dda49f4b440a30cb5d2af939828fd4ae3794e44f94df5a631ede42c1719bfdabf0253fe5175be898e" ++
    "750edc53370d2b")

/-- The client's Finished, sequence number 0 under the client handshake key. -/
def clientFinishedRecord : ByteArray := ofHex (
    "170303003575ec4dc238cce60b298044a71e219c56cc77b0517fe9b93c7a4bfc44d87f38f80338ac98fc46deb384bd1c" ++
    "aeacab6867d726c40546")

def clientAppRecord : ByteArray := ofHex (
    "1703030043a23f7054b62c94d0affafe8228ba55cbefacea42f914aa66bcab3f2b9819a8a5b46b395bd54a9a20441e2b" ++
    "62974e1f5a6292a2977014bd1e3deae63aeebb21694915e4")

def serverAppRecord : ByteArray := ofHex (
    "17030300432e937e11ef4ac740e538ad36005fc4a46932fc3225d05f82aa1b36e30efaf97d90e6dffc602dcb501a59a8" ++
    "fcc49c4bf2e5f0a21c0047c2abf332540dd032e167c2955d")

def clientAlertRecord : ByteArray := ofHex "1703030013c9872760655666b74d7ff1153efd6db6d0b0e3"
def serverAlertRecord : ByteArray := ofHex "1703030013b58fd67166ebf599d24720cfbe7efa7a8864a9"

/-- The server's handshake flight record: `sealRecord` with the server handshake key and IV
    (`RFC8448.server_handshake_keys` derives them with `trafficKeys sHsTraffic 16`). -/
theorem server_flight_record :
    Record.sealRecord serverHsKey serverHsIv 0 22 serverFlight = serverFlightRecord := by
  native_decide

/-- The client side of the same record: `openChecked` (what `Dir.open` runs) releases exactly
    the server's flight as handshake content. -/
theorem server_flight_record_opens :
    (Record.openChecked serverHsKey serverHsIv 0 (serverFlightRecord.extract 0 5)
      (serverFlightRecord.extract 5 serverFlightRecord.size)).toOption = some (serverFlight, 22) := by
  native_decide

/-- The client's Finished record, from the client handshake traffic secret through
    `Dir.ofSecret … 16` and `Dir.seal` (what `connect` runs). -/
theorem client_finished_record :
    ((Dir.ofSecret cHsTraffic (suiteKeyLen TLS_AES_128_GCM_SHA256)).seal 22 clientFinished).map
      (·.1) = some clientFinishedRecord := by
  native_decide

/-- Application data and close_notify, both directions: the client's records are sequence
    numbers 0 and 1 under `c ap traffic`; the server's are 1 and 2 under `s ap traffic` (its
    NewSessionTicket was record 0). -/
theorem application_records :
    let c := Dir.ofSecret cApTraffic (suiteKeyLen TLS_AES_128_GCM_SHA256)
    let s := { Dir.ofSecret sApTraffic (suiteKeyLen TLS_AES_128_GCM_SHA256) with seq := 1 }
    (c.seal 23 appPayload).map (·.1) = some clientAppRecord ∧
    ((c.seal 23 appPayload).bind fun (_, c') => (c'.seal 21 (alertBody 0)).map (·.1)) =
      some clientAlertRecord ∧
    (s.seal 23 appPayload).map (·.1) = some serverAppRecord ∧
    ((s.seal 23 appPayload).bind fun (_, s') => (s'.seal 21 (alertBody 0)).map (·.1)) =
      some serverAlertRecord := by
  native_decide

/-- `bad_record_mac`? -/
def badMac {α : Type} : Except Nat α → Bool
  | .error 20 => true
  | _ => false

/-- A flipped bit anywhere in the record body (ciphertext or tag) or in the header (the
    additional data) makes the receiving side refuse it with `bad_record_mac` (20). -/
theorem tampered_records_refused :
    let k := trafficKeys cApTraffic 16
    let r := clientAppRecord
    (Record.openChecked k.key k.iv 0 (r.extract 0 5) (r.extract 5 r.size)).toOption =
      some (appPayload, 23) ∧
    (List.range (r.size - 5)).all (fun i =>
      let b := r.extract 5 r.size
      badMac (Record.openChecked k.key k.iv 0 (r.extract 0 5) (b.set! i (b.get! i ^^^ 1)))) ∧
    badMac (Record.openChecked k.key k.iv 0 (ofHex "1703030044") (r.extract 5 r.size)) ∧
    badMac (Record.openChecked k.key k.iv 1 (r.extract 0 5) (r.extract 5 r.size)) := by
  native_decide

end LeanTLS.Spec.AESGCM
