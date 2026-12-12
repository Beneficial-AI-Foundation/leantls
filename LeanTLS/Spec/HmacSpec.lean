import LeanTLS.Spec.SHA2Spec
/-!
# HMAC, HKDF and the TLS 1.3 key schedule — the specification

Written from RFC 2104 (HMAC), RFC 5869 (HKDF), RFC 8446 §3.3–§3.4 (presentation language),
§4.4.4 (Finished), §7.1 (key schedule) and §7.3 (traffic keys), with no reference to the
implementation (`LeanTLS.HKDF`, `LeanTLS.KeySchedule`). The hash is FIPS 180-4's SHA-256 as
specified in `LeanTLS.Spec.SHA2` (`sha256`); `LeanTLS.Spec.HmacProps` proves that the functions
the binaries call compute these. Octet strings are `List UInt8`.
-/
namespace LeanTLS.Spec.Hmac
open LeanTLS.Spec.SHA2

abbrev Octets := List UInt8

/-- The hash function `H` (SHA-256, FIPS 180-4), its block length `B` and output length `L`. -/
def H (m : Octets) : Octets := sha256 m
def B : Nat := 64
def L : Nat := 32

/-! ## RFC 2104 HMAC -/

/-- RFC 2104 §2: the key `K` (hashed first if longer than `B` bytes) padded with zeros to `B`
bytes. -/
def paddedKey (K : Octets) : Octets :=
  let K := if K.length > B then H K else K
  K ++ List.replicate (B - K.length) 0

/-- `ipad` = the byte `0x36` repeated `B` times; `opad` = `0x5C` repeated `B` times. -/
def ipad : Octets := List.replicate B 0x36
def opad : Octets := List.replicate B 0x5c

/-- Bytewise XOR of two strings of the same length. -/
def xorS (a b : Octets) : Octets := List.zipWith (· ^^^ ·) a b

/-- RFC 2104 §2: `H(K XOR opad, H(K XOR ipad, text))`. -/
def hmac (K text : Octets) : Octets :=
  let K0 := paddedKey K
  H (xorS K0 opad ++ H (xorS K0 ipad ++ text))

/-! ## RFC 5869 HKDF -/

/-- §2.2 `HKDF-Extract(salt, IKM) = HMAC-Hash(salt, IKM)` (the salt is given explicitly; "not
provided" is `HashLen` zeros). -/
def extract (salt IKM : Octets) : Octets := hmac salt IKM

/-- §2.3 `T(0)` = empty string, `T(i) = HMAC-Hash(PRK, T(i-1) | info | i)` with `i` one octet. -/
def T (PRK info : Octets) : Nat → Octets
  | 0 => []
  | i + 1 => hmac PRK (T PRK info i ++ info ++ [(i + 1).toUInt8])

/-- §2.3 `HKDF-Expand(PRK, info, L)`: `N = ceil(L/HashLen)`,
`OKM` = the first `L` octets of `T(1) | T(2) | … | T(N)`; defined for `L ≤ 255·HashLen`
(`none` otherwise). -/
def expand (PRK info : Octets) (len : Nat) : Option Octets :=
  if len > 255 * L then none else
  let N := (len + L - 1) / L
  some (((List.range N).flatMap fun i => T PRK info (i + 1)).take len)

/-! ## RFC 8446 §3.3–§3.4 presentation language -/

/-- `uint16`: two octets, network byte order. -/
def uint16 (x : Nat) : Octets := [(x / 256 % 256).toUInt8, (x % 256).toUInt8]

/-- `opaque v<0..255>`: a one-octet length, then the octets. -/
def vec8 (v : Octets) : Octets := (v.length % 256).toUInt8 :: v

/-- An ASCII label's octets. -/
def ascii (s : String) : Octets := s.toUTF8.data.toList

/-! ## RFC 8446 §7.1 key schedule (SHA-256 cipher suites) -/

/-- `struct { uint16 length = Length; opaque label<7..255> = "tls13 " + Label;
opaque context<0..255> = Context; } HkdfLabel;` -/
def hkdfLabel (length : Nat) (label : String) (context : Octets) : Octets :=
  uint16 length ++ vec8 (ascii "tls13 " ++ ascii label) ++ vec8 context

/-- `HKDF-Expand-Label(Secret, Label, Context, Length) = HKDF-Expand(Secret, HkdfLabel, Length)`. -/
def expandLabel (secret : Octets) (label : String) (context : Octets) (length : Nat) : Option Octets :=
  expand secret (hkdfLabel length label context) length

/-- `Transcript-Hash(M) = Hash(M)` (the messages are given concatenated). -/
def transcriptHash (msgs : Octets) : Octets := H msgs

/-- `Derive-Secret(Secret, Label, Messages) =
HKDF-Expand-Label(Secret, Label, Transcript-Hash(Messages), Hash.length)`. -/
def deriveSecret (secret : Octets) (label : String) (msgs : Octets) : Option Octets :=
  expandLabel secret label (transcriptHash msgs) L

/-- "0": a string of `Hash.length` zero octets. -/
def zero : Octets := List.replicate L 0

/-- The secrets of §7.1's diagram without a PSK. -/
structure Secrets where
  early : Octets
  handshake : Octets
  clientHs : Octets
  serverHs : Octets
  master : Octets

/-- The ladder below the early secret, with "0" (`z`) and the early secret given. -/
def ladder (z early dhe chsh : Octets) : Option Secrets := do
  let d1 ← deriveSecret early "derived" []
  let hs := extract d1 dhe
  let c ← deriveSecret hs "c hs traffic" chsh
  let s ← deriveSecret hs "s hs traffic" chsh
  let d2 ← deriveSecret hs "derived" []
  pure ⟨early, hs, c, s, extract d2 z⟩

/-- §7.1 (no PSK: `PSK = 0`, salt of the first Extract = 0):
```
Early Secret = HKDF-Extract(0, 0)
Handshake Secret = HKDF-Extract(Derive-Secret(Early Secret, "derived", ""), (EC)DHE)
client_handshake_traffic_secret = Derive-Secret(Handshake Secret, "c hs traffic", ClientHello...ServerHello)
server_handshake_traffic_secret = Derive-Secret(Handshake Secret, "s hs traffic", ClientHello...ServerHello)
Master Secret = HKDF-Extract(Derive-Secret(Handshake Secret, "derived", ""), 0)
``` -/
def secrets (dhe chsh : Octets) : Option Secrets :=
  ladder zero (extract zero zero) dhe chsh

/-- §7.1: `client/server_application_traffic_secret_0 =
Derive-Secret(Master Secret, "c ap traffic" / "s ap traffic", ClientHello...server Finished)`. -/
def appSecrets (master toServerFinished : Octets) : Option (Octets × Octets) := do
  let c ← deriveSecret master "c ap traffic" toServerFinished
  let s ← deriveSecret master "s ap traffic" toServerFinished
  pure (c, s)

/-- §7.2: `application_traffic_secret_N+1 =
HKDF-Expand-Label(application_traffic_secret_N, "traffic upd", "", Hash.length)`. -/
def nextSecret (secret : Octets) : Option Octets := expandLabel secret "traffic upd" [] L

/-- §7.3: `[sender]_write_key = HKDF-Expand-Label(Secret, "key", "", key_length)`,
`[sender]_write_iv = HKDF-Expand-Label(Secret, "iv", "", iv_length)`, with `iv_length = 12`
(§5.3: the AEADs used have `N_MAX ≥ 8`, and both suites use 12). -/
def writeKey (secret : Octets) (keyLength : Nat) : Option Octets := expandLabel secret "key" [] keyLength
def writeIV (secret : Octets) : Option Octets := expandLabel secret "iv" [] 12

/-- §4.4.4: `finished_key = HKDF-Expand-Label(BaseKey, "finished", "", Hash.length)`,
`verify_data = HMAC(finished_key, Transcript-Hash(Handshake Context, Certificate*,
CertificateVerify*))`. -/
def verifyData (baseKey transcript : Octets) : Option Octets := do
  let fk ← expandLabel baseKey "finished" [] L
  pure (hmac fk (transcriptHash transcript))

end LeanTLS.Spec.Hmac
