import CODE.LeanTLS
import CODE.LeanBrowse
import SPEC.LeanTLSSpec.Data.Kernel
import SPEC.LeanTLSSpec.Data.Native
import SPEC.LeanTLSSpec.Data.RFC8448
import SPEC.LeanTLSSpec.Data.Server
import SPEC.LeanTLSSpec.Data.Signatures
import SPEC.LeanTLSSpec.Data.X509
/-!
# Correctness: Known answers

The cryptography gives exactly the published answers of the official test cases (FIPS, RFC 4231, RFC
5869, RFC 7748, RFC 8439, RFC 6979, RFC 8448).
-/

namespace LeanTLSSpec

open LeanTLS LeanTLS.Spec in
/--PRIMARY SPEC
SHA-256 gives the published answers for the official test messages of FIPS 180-4: the empty message,
"abc", and a 56-byte message that needs two blocks.
-/
def sha256_known_answers : Prop :=
  (SHA256.hash ByteArray.empty =
    ofHex "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855") ∧
  (SHA256.hash (ofString "abc") =
    ofHex "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad") ∧
  (SHA256.hash (ofString "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq") =
    ofHex "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")

open LeanTLS LeanTLS.Spec in
/--PRIMARY SPEC
HMAC-SHA256 and HKDF give the published answers of the official test cases: RFC 4231 cases 2 and 6
(the second with a key longer than one block) and RFC 5869 case 1.
-/
def hmac_hkdf_known_answers : Prop :=
  (hmac (ofString "Jefe") (ofString "what do ya want for nothing?") =
    ofHex "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843") ∧
  (hmac (mapBytes (fun _ => 0xaa) (zeros 131))
      (ofString "Test Using Larger Than Block-Size Key - Hash Key First") =
    ofHex "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54") ∧
  (let prk := HKDF.extract (ofHex "000102030405060708090a0b0c")
      (ofHex "0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b");
    prk = ofHex "077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5" ∧
    HKDF.expand prk (ofHex "f0f1f2f3f4f5f6f7f8f9") 42 =
      ofHex ("3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf" ++
             "34007208d5b887185865"))

open LeanTLS LeanTLS.Spec in
/--PRIMARY SPEC
ChaCha20, Poly1305 and their combination give the published answers of RFC 8439 (the block function,
the authentication tag and the encrypted sample text), and changing one bit of that encrypted text
makes decryption refuse it.
-/
def chacha20_poly1305_known_answers : Prop :=
  (ChaCha20.block (ofHex "000102030405060708090a0b0c0d0e0f101112131415161718191a1b1c1d1e1f") 1
      (ofHex "000000090000004a00000000") =
    ofHex ("10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4e" ++
           "d2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e")) ∧
  (Poly1305.mac (ofHex "85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b")
      (ofString "Cryptographic Forum Research Group") =
    ofHex "a8061dc1305136c6c22b8baf0c0127a9") ∧
  (let c := AEAD.sealMsg rfc8439Key rfc8439Nonce rfc8439Aad rfc8439Pt;
    c.extract 0 16 = ofHex "d31a8d34648e60db7b86afbc53ef7ec2" ∧
    c.extract 114 130 = ofHex "1ae10b594f09e26a7e902ecbd0600691") ∧
  (let c := AEAD.sealMsg rfc8439Key rfc8439Nonce rfc8439Aad rfc8439Pt;
    AEAD.openMsg rfc8439Key rfc8439Nonce rfc8439Aad (c.set! 0 (c.get! 0 ^^^ 1)) = none)

open LeanTLS LeanTLS.Spec in
/--PRIMARY SPEC
X25519 key agreement gives the published answers of RFC 7748: the first test vector and Alice's and
Bob's public keys, and both sides compute the same shared secret.
-/
def x25519_known_answers : Prop :=
  (X25519.x25519 (ofHex "a546e36bf0527c9d3b16154b82465edd62144c0ac1fc5a18506a2244ba449ac4")
      (ofHex "e6db6867583030db3594c1a424b15f7c726624ec26b3353b10a903a6d0ab1c4c") =
    ofHex "c3da55379de9c6908e94ea4df28d084f32eccf03491c71f754b4075577a28552") ∧
  (X25519.publicKey aliceSk =
    ofHex "8520f0098930a754748b7ddcb43ef75a0dbf3a0d26381af4eba4a98eaa9b4e6a") ∧
  (X25519.publicKey bobSk =
    ofHex "de9edb7d7b7dc1b4d35b61c2ece435373f8343c85b78674dadfc7e146f882b4f") ∧
  (X25519.x25519 aliceSk (X25519.publicKey bobSk) =
    X25519.x25519 bobSk (X25519.publicKey aliceSk))

open LeanTLS LeanTLS.TLS13 LeanTLS.Spec.RFC8448 in
/--PRIMARY SPEC
The key exchange of the example TLS 1.3 handshake published in RFC 8448 (section 3) gives exactly
the published values: both X25519 public keys and the shared secret.
-/
def rfc8448_key_exchange : Prop :=
  (X25519.publicKey clientSk = clientPk ∧ X25519.publicKey serverSk = serverPk) ∧
  (X25519.x25519 clientSk serverPk = sharedSecret)

open LeanTLS LeanTLS.TLS13 LeanTLS.Spec in
/--PRIMARY SPEC
The server's ECDSA P-256 signatures give the published answer of RFC 6979 (A.2.5, message "sample"):
the same secret per-signature number and the same signature, and the encoded signature reads back to
the same two numbers.
-/
def ecdsa_rfc6979_known_answers : Prop :=
  (Sign.rfc6979 EC.P256 rfc6979Key sampleHash =
      some 0xA6E3C57DD01ABE90086538398355DD4C3B17AA873382B0F24D6129493D8AAD60) ∧
  (Sign.ecdsaSign EC.P256 rfc6979Key sampleHash =
      some (0xEFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716,
            0xF7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8)) ∧
  (EC.parseSig (Sign.derSig 0xEFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716
      0xF7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8) =
    some (0xEFD48B2AACB6A8FD1140DD9CD45E81D69D2C877B56AAF991C34D0EA84EAF3716,
          0xF7CB1C942D657C41D436C7A1B6E29F65F3E900DBB9AFF4064DC4AB2F843ACDA8))

open LeanTLS LeanTLS.EC LeanTLS.Spec.Signatures in
/--PRIMARY SPEC
The built-in base points of the P-256 and P-384 curves lie on their curves.
-/
def curve_known_answers : Prop :=
  (P256.onCurve P256.gx P256.gy = true) ∧
  (P384.onCurve P384.gx P384.gy = true)

open LeanTLS LeanTLS.X509 LeanTLS.Spec.X509Specs in
/--PRIMARY SPEC
Certificate dates are turned into day numbers correctly in the checked cases: 1 January 1970 is day
0, 1 March 2000 is day 11017, and 2024 has a 29 February.
-/
def date_known_answers : Prop :=
  (ASN1.daysFromCivil 1970 1 1 = 0) ∧
  (ASN1.daysFromCivil 2000 3 1 = 11017) ∧
  (ASN1.daysFromCivil 2024 3 1 - ASN1.daysFromCivil 2024 2 28 = 2)

end LeanTLSSpec
