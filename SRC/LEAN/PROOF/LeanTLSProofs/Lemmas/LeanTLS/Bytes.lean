import CODE.LeanTLS.Bytes
/-!
# Lemmas about `LeanTLS.Bytes`

Proofs moved out of `CODE/LeanTLS/Bytes.lean`: the code module keeps only the implementation.
-/

namespace LeanTLS

/-- Specification view of `byteAt`. -/
theorem byteAt_eq_getD (b : ByteArray) (i : Nat) : byteAt b i = b.data.getD i 0 := by
  unfold byteAt Array.getD
  split
  · next h => rw [dite_eq_left (show i < b.data.size from h)]; exact ByteArray.getElem_eq_getElem_data
  · next h => rw [dite_eq_right (show ¬ i < b.data.size from h)]

@[simp] theorem zeros_size (n : Nat) : (zeros n).size = n := by
  simp [zeros, ByteArray.size]

@[simp] theorem u8_size (x : Nat) : (u8 x).size = 1 := rfl

@[simp] theorem be16_size (x : Nat) : (be16 x).size = 2 := rfl

@[simp] theorem be24_size (x : Nat) : (be24 x).size = 3 := rfl

@[simp] theorem beN_size (n x : Nat) : (beN n x).size = n := by
  simp [beN, ByteArray.size]

@[simp] theorem leN_size (n x : Nat) : (leN n x).size = n := by
  simp [leN, ByteArray.size]

theorem rd16_be16 (x : Nat) (h : x < 65536) : rd16 (be16 x) 0 = x := by
  simp [rd16, rd8, byteAt_eq_getD, be16, Nat.toUInt8]
  omega

theorem rd24_be24 (x : Nat) (h : x < 16777216) : rd24 (be24 x) 0 = x := by
  simp [rd24, rd8, byteAt_eq_getD, be24, Nat.toUInt8]
  omega

theorem rd8_u8 (x : Nat) (h : x < 256) : rd8 (u8 x) 0 = x := by
  simp [rd8, byteAt_eq_getD, u8, Nat.toUInt8]
  omega

@[simp] theorem xorWith_size (a b : ByteArray) : (xorWith a b).size = a.size :=
  Array.size_ofFn

theorem byteAt_eq (b : ByteArray) (i : Nat) (h : i < b.data.size) : byteAt b i = b.data[i] := by
  unfold byteAt; split
  · exact ByteArray.getElem_eq_getElem_data
  · contradiction

theorem byteAt_xorWith (a b : ByteArray) (i : Nat) (h : i < a.size) :
    byteAt (xorWith a b) i = byteAt a i ^^^ byteAt b i := by
  have h' : i < (xorWith a b).data.size := by
    show i < (xorWith a b).size; rw [xorWith_size]; exact h
  rw [byteAt_eq _ _ h']
  simp only [xorWith, Array.getElem_ofFn]

/-- XOR with the same pad twice is the identity: the core of stream-cipher decryption. -/
theorem xorWith_xorWith (a b : ByteArray) : xorWith (xorWith a b) b = a := by
  apply ByteArray.ext
  apply Array.ext
  · exact (xorWith_size _ b).trans (xorWith_size a b)
  · intro i h1 h2
    have hi : i < (xorWith a b).size := by rw [xorWith_size]; exact h2
    have e := byteAt_xorWith (xorWith a b) b i hi
    rw [byteAt_xorWith a b i h2, UInt8.xor_assoc, UInt8.xor_self, UInt8.xor_zero,
      byteAt_eq _ _ h1, byteAt_eq _ _ h2] at e
    exact e

private theorem foldl_keep (l : List Nat) (x : UInt8) : l.foldl (fun acc _ => acc) x = x := by
  induction l generalizing x <;> simp_all

theorem ctEq_self (a : ByteArray) : ctEq a a = true := by
  simp [ctEq, UInt8.xor_self, UInt8.or_zero, foldl_keep]

end LeanTLS

