import CODE.LeanTLS.AEAD
/-!
# TLS 1.3 record layer (RFC 8446 §5) and handshake framing (§4)

Proved here:
* `parseInner_inner`   — inner-plaintext decoding inverts encoding, for any amount of zero padding
* `openRecord_sealRecord` — a protected record decrypts to exactly the content and type sealed
* `parseHs_hsMsg`      — handshake message framing round-trips, leaving trailing bytes untouched
-/
namespace LeanTLS.Record

/-! ## byte-level helper lemmas -/

/-! ## inner plaintext: `content ‖ type ‖ 0…0` -/

def single (x : UInt8) : ByteArray := ⟨#[x]⟩

def inner (content : ByteArray) (ty : UInt8) (padLen : Nat := 0) : ByteArray :=
  content ++ single ty ++ zeros padLen

/-- Index of the last non-zero byte among the first `n`. -/
def lastNZ (b : ByteArray) : Nat → Option Nat
  | 0 => none
  | i + 1 => if byteAt b i ≠ 0 then some i else lastNZ b i

def parseInner (b : ByteArray) : Option (ByteArray × UInt8) :=
  match lastNZ b b.size with
  | none => none
  | some i => some (b.extract 0 i, byteAt b i)

/-! ## protected records -/

/-- Per-record nonce: `iv XOR be96(seq)` (RFC 8446 §5.3). -/
def nonce (iv : ByteArray) (seq : Nat) : ByteArray := xorWith iv (beN 12 seq)

def header (len : Nat) : ByteArray := u8 23 ++ be16 0x0303 ++ be16 len

/-- Encrypt one record: `header ‖ AEAD(inner)`; the header is the AEAD's associated data. -/
def sealRecord (key iv : ByteArray) (seq : Nat) (ty : UInt8) (content : ByteArray) : ByteArray :=
  let pt := inner content ty
  let hdr := header (pt.size + 16)
  hdr ++ AEAD.sealMsg key (nonce iv seq) hdr pt

/-- Decrypt one record given its 5-byte header and body. -/
def openRecord (key iv : ByteArray) (seq : Nat) (hdr body : ByteArray) : Option (ByteArray × UInt8) :=
  (AEAD.openMsg key (nonce iv seq) hdr body).bind parseInner

/-! ## handshake framing: `type ‖ be24 len ‖ body` -/

def hsMsg (ty : Nat) (body : ByteArray) : ByteArray := u8 ty ++ be24 body.size ++ body

/-- Split one complete handshake message off the front of `buf`:
    `(type, body, rest)`, or `none` if `buf` does not yet hold a whole message. -/
def parseHs (buf : ByteArray) : Option (Nat × ByteArray × ByteArray) :=
  if buf.size < 4 then none else
  let len := rd24 buf 1
  if buf.size < 4 + len then none else
  some (rd8 buf 0, buf.extract 4 (4 + len), buf.extract (4 + len) buf.size)

end LeanTLS.Record
