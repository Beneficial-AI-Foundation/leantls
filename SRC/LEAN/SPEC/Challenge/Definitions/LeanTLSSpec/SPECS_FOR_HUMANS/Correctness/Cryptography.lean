import LeanTLSSpec.SECONDARY_SPECS.Rfc9846
import LeanTLSSpec.SECONDARY_SPECS.ServerSide
import LeanTLSSpec.SECONDARY_SPECS.Engine
import LeanTLSSpec.SECONDARY_SPECS.Primitives
import LeanTLSSpec.SECONDARY_SPECS.ConstantTime
import LeanTLSSpec.SECONDARY_SPECS.Rfc9846Changes
import LeanTLSSpec.SECONDARY_SPECS.Mathematics
import LeanTLSSpec.SECONDARY_SPECS.Browser
/-!
# Correctness: The cryptographic algorithms match their standards

Primary specs (shown on veriapps.org; `specs.csv` is generated from these docstrings).
Each is the conjunction of the secondary specs it rests on; the proof of the same name is
in `SRC/LEAN/PROOFS/LeanTLSProofs/Correctness/Cryptography.lean`.
-/

namespace LeanTLSSpec

/--PRIMARY SPEC
SHA-256, SHA-384 and SHA-512 give, for every input, the result the FIPS 180-4 standard defines.
-/
def sha2_is_fips_180_4 : Prop :=
  LeanTLS.Requirements.Spec.T62_sha2

/--PRIMARY SPEC
ChaCha20, Poly1305 and the combined ChaCha20-Poly1305 encryption give, for every 32-byte key and
every input, the results RFC 8439 defines; decryption accepts a message exactly when RFC 8439's
decryption does, and returns the same plaintext.
-/
def chacha20_poly1305_is_rfc_8439 : Prop :=
  LeanTLS.Requirements.Spec.T76_chacha_poly

/--PRIMARY SPEC
AES-128-GCM decrypts every message it encrypted back to the original, and accepts a ciphertext
only with its correct 16-byte tag; it reproduces published test vectors for AES and AES-GCM. The
AES S-box is computed from the FIPS 197 formula (an inverse in the finite field followed by an
affine map) without table lookups.
-/
def aes_128_gcm_decrypts_what_it_encrypts : Prop :=
  LeanTLS.Requirements.Spec.T49_aes ∧
  LeanTLS.Requirements.Spec.T50_gcm

/--PRIMARY SPEC
X25519 key exchange gives, for every private key and public value, the result RFC 7748 §5
defines.
-/
def x25519_is_rfc_7748 : Prop :=
  LeanTLS.Requirements.Spec.T78_x25519

/--PRIMARY SPEC
RSA signature checks (PKCS#1 v1.5 and PSS) accept a signature exactly when RFC 8017 calls it
valid, and ECDSA checks on P-256 and P-384 exactly when SEC 1 does. For P-521 the same holds on
condition that its group order passes the Fermat test, which follows from the separately proved
fact that the order is prime.
-/
def signature_checks_follow_the_standards : Prop :=
  LeanTLS.Requirements.Spec.T63_rsa_verify ∧
  LeanTLS.Requirements.Spec.T64_ecdsa

/--PRIMARY SPEC
Every ECDSA signature the server makes on P-256, P-384 or P-521 verifies under its public key,
as FIPS 186-5 and SEC 1 require, including the fixed-time P-256 code that actually runs. Every
RSA-PSS signature verifies too, provided the RSA key's two secret numbers p and q really are
prime, which LeanTLS does not check when it loads the key.
-/
def server_signatures_verify : Prop :=
  LeanTLSMath.Requirements.Spec.T82_ecdsa_sign ∧
  LeanTLSMath.Requirements.Spec.T82_digits ∧
  LeanTLSMath.Requirements.Spec.T83_pss_sign

/--PRIMARY SPEC
The group order of the P-521 curve is a prime number, proved with a primality certificate that
Lean's kernel checks, and multiplying the base point of P-256, P-384 or P-521 by its group order
gives the point at infinity, as the standards state.
-/
def p521_group_order_is_prime : Prop :=
  LeanTLSMath.Requirements.Spec.T81_orders

/--PRIMARY SPEC
Certificate and key files in PEM format are read as RFC 7468 and RFC 4648 describe: base64
decoding accepts exactly the strict encodings of data, and the certificates read from a file are
exactly its CERTIFICATE blocks, in order.
-/
def pem_files_are_read_as_rfc_7468 : Prop :=
  LeanTLS.Requirements.Spec.T65_pem

end LeanTLSSpec
