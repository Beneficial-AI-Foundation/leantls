import LeanTLS.EC
/-!
# NIST P-521 (verification only)

Curve constants from SP 800-186 §3.2.1.5 / SEC 2 §2.6.1. Only the public-key side is used:
`X509` accepts P-521 keys (`secp521r1`) in certificates and verifies ECDSA signatures made with
them (one system root uses this curve). There is no P-521 signing, key exchange or
CertificateVerify scheme. The generic `EC.Curve` code and its proofs
(`LeanTLS.Curve.Props`, `LeanTLS.Curve.ECDSAProps`) apply unchanged; `Curve.Primes` certifies
`p` and `n`.
-/
namespace LeanTLS.EC

def P521 : Curve where
  p := 2 ^ 521 - 1
  a := 2 ^ 521 - 1 - 3
  b := 0x0051953eb9618e1c9a1f929a21a0b68540eea2da725b99b315f3b8b489918ef109e156193951ec7e937b1652c0bd3bb1bf073573df883d2c34f1ef451fd46b503f00
  n := 0x01fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffa51868783bf2f966b7fcc0148f709a5d03bb5c9b8899c47aebb6fb71e91386409
  gx := 0x00c6858e06b70404e9cd9e3ecb662395b4429c648139053fb521f828af606b4d3dbaa14b5e77efe75928fe1dc127a2ffa8de3348b3c1856a429bf97e7e31c2e5bd66
  gy := 0x011839296a789a3bc0045c8a5fb42c7d1bd998f54449579b446817afbd17273e662c97ee72995ef42640c550b9013fad0761353c7086a272c24088be94769fd16650
  len := 66

end LeanTLS.EC
