import LeanTLS.SHA256
import LeanTLS.SHA512
import LeanTLS.Spec.SHA2Spec
/-!
# SHA-256 / SHA-384 / SHA-512 implement FIPS 180-4

`sha256_eq`, `sha512_eq`, `sha384_eq`: for every message, `SHA256.hash`, `SHA512.hash512` and
`SHA512.hash384` (the functions every caller uses: HMAC, HKDF, the transcript hash, signature
verification) return the octets of the FIPS 180-4 specification in `LeanTLS.Spec.SHA2Spec`.
The constant tables of the code are checked against the specification's prime-root definition by
the kernel (`decide +kernel`).
-/
namespace LeanTLS.Spec.SHA2Props
open LeanTLS LeanTLS.Spec.SHA2

/-! ## Generic facts -/

theorem fold_nd {α : Type} (n : Nat) (g : Nat → α → α) (init : α) :
    Nat.fold n (fun i _ x => g i x) init = (List.range n).foldl (fun x i => g i x) init := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.fold_succ, ih, List.range_succ, List.foldl_append]; rfl

theorem getElem!_eq_getD {α : Type} [Inhabited α] (a : Array α) (t : Nat) :
    a[t]! = a.toList.getD t default := by
  by_cases h : t < a.size
  · simp [List.getD_eq_getElem?_getD, h]
  · simp [List.getD_eq_getElem?_getD, h]

theorem push_getElem! {α : Type} [Inhabited α] (a : Array α) (x : α) (t : Nat) :
    (a.push x)[t]! = if t < a.size then a[t]! else if t = a.size then x else default := by
  simp only [getElem!_eq_getD, Array.toList_push, List.getD_eq_getElem?_getD,
    List.getElem?_append]
  split
  · simp_all
  · rename_i h
    simp only [Array.length_toList] at h ⊢
    by_cases h2 : t = a.size
    · subst h2; simp
    · have : t - a.size ≠ 0 := by omega
      simp only [h2, ite_false]
      rw [List.getElem?_singleton]; simp [this, h]

theorem byteAt_octet (b : ByteArray) (i : Nat) : byteAt b i = octet b.data.toList i := by
  rw [byteAt_eq_getD]; simp only [octet, List.getD_eq_getElem?_getD, Array.getD]
  split
  · rename_i h
    rw [List.getElem?_eq_getElem (by simpa using h)]; simp [Array.getInternal]
  · rename_i h
    rw [List.getElem?_eq_none (by rw [Array.length_toList]; omega)]; rfl

theorem beN_toList (n x : Nat) : (beN n x).data.toList = bigEndian n x := by
  apply List.ext_getElem
  · simp [beN, bigEndian]
  · intro i h1 h2
    simp [beN, bigEndian]

theorem append_toList (a b : ByteArray) : (a ++ b).data.toList = a.data.toList ++ b.data.toList := by
  simp [ByteArray.data_append]

/-! ## SHA-256 -/

section S256
open SHA256

/-- The implementation's state as the specification's working variables. -/
def toVars (s : SHA256.State) : W32.Vars := ⟨s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h⟩

/-- The round constants of the code are FIPS 180-4's (cube roots of the first 64 primes). -/
theorem K_eq : SHA256.K.toList = K256 := by decide +kernel

/-- The initial hash value of the code is FIPS 180-4's (square roots of the first 8 primes). -/
theorem H0_eq : H256 = [H0.a, H0.b, H0.c, H0.d, H0.e, H0.f, H0.g, H0.h] := by decide +kernel

theorem K_get (t : Nat) : SHA256.K[t]! = K256.getD t 0 := by
  rw [getElem!_eq_getD, K_eq]; rfl

theorem ssig0_eq (x : UInt32) : ssig0 x = W32.sigma0 x := rfl
theorem ssig1_eq (x : UInt32) : ssig1 x = W32.sigma1 x := rfl

theorem round_eq (w : Array UInt32) (t : Nat) (s : State) :
    toVars (round w t s) = W32.round (K256.getD t 0) w[t]! (toVars s) := by
  unfold round; rw [K_get]; rfl

theorem word_eq (b : ByteArray) (i : Nat) : word b i = W32.word b.data.toList i := by
  simp only [word, W32.word, byteAt_octet]

theorem schedule_aux (M : Nat → UInt32) (w0 : Array UInt32) (hs : w0.size = 16)
    (h0 : ∀ t < 16, w0[t]! = M t) : ∀ n,
    ((List.range n).foldl (fun w i => w.push (ssig1 w[i + 14]! + w[i + 9]! + ssig0 w[i + 1]! + w[i]!)) w0).size = 16 + n ∧
    ∀ t < 16 + n, ((List.range n).foldl
      (fun w i => w.push (ssig1 w[i + 14]! + w[i + 9]! + ssig0 w[i + 1]! + w[i]!)) w0)[t]! =
      W32.schedule M t := by
  intro n
  induction n with
  | zero =>
    refine ⟨hs, fun t ht => ?_⟩
    simp only [List.range_zero, List.foldl_nil]
    rw [W32.schedule, if_pos (by omega)]; exact h0 t (by omega)
  | succ n ih =>
    obtain ⟨ihs, ihv⟩ := ih
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨by simp [ihs]; omega, fun t ht => ?_⟩
    rw [push_getElem!]
    split
    · exact ihv t (by omega)
    · rw [if_pos (by omega)]
      have ht' : t = n + 16 := by omega
      subst ht'
      rw [ihv _ (by omega), ihv _ (by omega), ihv _ (by omega), ihv _ (by omega)]
      conv => rhs; rw [W32.schedule, if_neg (by omega)]
      rfl

theorem schedule_get (blk : ByteArray) (off t : Nat) (ht : t < 64) :
    (schedule blk off)[t]! = W32.schedule (fun j => word blk (off + 4 * j)) t := by
  have e : schedule blk off = (List.range 48).foldl
      (fun w i => w.push (ssig1 w[i + 14]! + w[i + 9]! + ssig0 w[i + 1]! + w[i]!))
      (Array.ofFn (n := 16) fun t => word blk (off + 4 * t.val)) := by
    unfold schedule; exact fold_nd _ _ _
  rw [e]
  refine (schedule_aux _ _ (by simp) (fun t ht => ?_) 48).2 t (by omega)
  simp [ht]

theorem rounds_aux (w : Array UInt32) (W : Nat → UInt32) (h : State) : ∀ n, (∀ t < n, w[t]! = W t) →
    toVars ((List.range n).foldl (fun s t => round w t s) h) = W32.rounds W n (toVars h) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hw
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [round_eq, ih (fun t ht => hw t (by omega)), hw n (by omega)]
    rfl

theorem compress_eq (h : State) (blk : ByteArray) (off : Nat) :
    toVars (compress h blk off) = W32.compress (toVars h) (fun j => word blk (off + 4 * j)) := by
  unfold compress
  simp only
  rw [fold_nd 64 (fun t s => round (schedule blk off) t s)]
  have := rounds_aux (schedule blk off) _ h 64 (fun t ht => schedule_get blk off t ht)
  unfold W32.compress
  rw [← this]
  rfl

theorem pad_eq (m : ByteArray) : (pad m).data.toList = W32.pad m.data.toList := by
  unfold pad W32.pad
  simp only [append_toList, beN_toList]
  have hl : m.data.toList.length = m.size := by rw [Array.length_toList]; rfl
  rw [hl, Nat.mul_comm 8 m.size]
  have hz : W32.padK m.size = padZeros m.size := by unfold W32.padK padZeros; omega
  rw [hz]
  simp [u8, zeros]

theorem digest_eq (h : State) :
    (digestBytes h).data.toList = (toVars h).toList.flatMap fun x => bigEndian 4 x.toNat := by
  simp [digestBytes, beN_toList, toVars, W32.Vars.toList]

theorem foldl_compress (p : ByteArray) : ∀ (l : List Nat) (h : State),
    toVars (l.foldl (fun h k => compress h p (64 * k)) h) =
      l.foldl (fun H i => W32.compress H (W32.blockWord p.data.toList i)) (toVars h) := by
  intro l
  induction l with
  | nil => intro h; rfl
  | cons k l ih =>
    intro h
    simp only [List.foldl_cons]
    have hw : (fun j => word p (64 * k + 4 * j)) = W32.blockWord p.data.toList k := by
      funext j; rw [word_eq]; rfl
    rw [ih, compress_eq, hw]

/-- **SHA-256 is FIPS 180-4's SHA-256**, for every message. -/
theorem sha256_eq (m : ByteArray) : (SHA256.hash m).data.toList = sha256 m.data.toList := by
  unfold SHA256.hash sha256
  simp only
  rw [digest_eq, foldl_compress, ← pad_eq]
  have hs : (pad m).size = (pad m).data.toList.length := by rw [Array.length_toList]; rfl
  have hv : W32.Vars.ofList H256 = toVars H0 := by rw [H0_eq]; rfl
  rw [hs, hv]

end S256

/-! ## SHA-512 and SHA-384 -/

section S512
open SHA512

def toVars64 (s : SHA512.State) : W64.Vars := ⟨s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h⟩

/-- The round constants of the code are FIPS 180-4's (cube roots of the first 80 primes). -/
theorem K512_eq : SHA512.K.toList = K512 := by decide +kernel

/-- The SHA-512 and SHA-384 initial hash values are FIPS 180-4's (square roots of the first 16
primes). -/
theorem H512_eq : Spec.SHA2.H512 =
    [SHA512.H512.a, SHA512.H512.b, SHA512.H512.c, SHA512.H512.d, SHA512.H512.e, SHA512.H512.f,
      SHA512.H512.g, SHA512.H512.h] := by decide +kernel
theorem H384_eq : Spec.SHA2.H384 =
    [SHA512.H384.a, SHA512.H384.b, SHA512.H384.c, SHA512.H384.d, SHA512.H384.e, SHA512.H384.f,
      SHA512.H384.g, SHA512.H384.h] := by decide +kernel

theorem K512_get (t : Nat) : SHA512.K[t]! = K512.getD t 0 := by
  rw [getElem!_eq_getD, K512_eq]; rfl

theorem round64_eq (w : Array UInt64) (t : Nat) (s : State) :
    toVars64 (round w t s) = W64.round (K512.getD t 0) w[t]! (toVars64 s) := by
  unfold round; rw [K512_get]; rfl

theorem word64_eq (b : ByteArray) (i : Nat) : word b i = W64.word b.data.toList i := by
  simp only [word, W64.word, byteAt_octet]

theorem schedule64_aux (M : Nat → UInt64) (w0 : Array UInt64) (hs : w0.size = 16)
    (h0 : ∀ t < 16, w0[t]! = M t) : ∀ n,
    ((List.range n).foldl (fun w i => w.push (ssig1 w[i + 14]! + w[i + 9]! + ssig0 w[i + 1]! + w[i]!)) w0).size = 16 + n ∧
    ∀ t < 16 + n, ((List.range n).foldl
      (fun w i => w.push (ssig1 w[i + 14]! + w[i + 9]! + ssig0 w[i + 1]! + w[i]!)) w0)[t]! =
      W64.schedule M t := by
  intro n
  induction n with
  | zero =>
    refine ⟨hs, fun t ht => ?_⟩
    simp only [List.range_zero, List.foldl_nil]
    rw [W64.schedule, if_pos (by omega)]; exact h0 t (by omega)
  | succ n ih =>
    obtain ⟨ihs, ihv⟩ := ih
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    refine ⟨by simp [ihs]; omega, fun t ht => ?_⟩
    rw [push_getElem!]
    split
    · exact ihv t (by omega)
    · rw [if_pos (by omega)]
      have ht' : t = n + 16 := by omega
      subst ht'
      rw [ihv _ (by omega), ihv _ (by omega), ihv _ (by omega), ihv _ (by omega)]
      conv => rhs; rw [W64.schedule, if_neg (by omega)]
      rfl

theorem schedule64_get (blk : ByteArray) (off t : Nat) (ht : t < 80) :
    (schedule blk off)[t]! = W64.schedule (fun j => word blk (off + 8 * j)) t := by
  have e : schedule blk off = (List.range 64).foldl
      (fun w i => w.push (ssig1 w[i + 14]! + w[i + 9]! + ssig0 w[i + 1]! + w[i]!))
      (Array.ofFn (n := 16) fun t => word blk (off + 8 * t.val)) := by
    unfold schedule; exact fold_nd _ _ _
  rw [e]
  refine (schedule64_aux _ _ (by simp) (fun t ht => ?_) 64).2 t (by omega)
  simp [ht]

theorem rounds64_aux (w : Array UInt64) (W : Nat → UInt64) (h : State) : ∀ n, (∀ t < n, w[t]! = W t) →
    toVars64 ((List.range n).foldl (fun s t => round w t s) h) = W64.rounds W n (toVars64 h) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hw
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    rw [round64_eq, ih (fun t ht => hw t (by omega)), hw n (by omega)]
    rfl

theorem compress64_eq (h : State) (blk : ByteArray) (off : Nat) :
    toVars64 (compress h blk off) = W64.compress (toVars64 h) (fun j => word blk (off + 8 * j)) := by
  unfold compress
  simp only
  rw [fold_nd 80 (fun t s => round (schedule blk off) t s)]
  have := rounds64_aux (schedule blk off) _ h 80 (fun t ht => schedule64_get blk off t ht)
  unfold W64.compress
  rw [← this]
  rfl

theorem pad64_eq (m : ByteArray) : (pad m).data.toList = W64.pad m.data.toList := by
  unfold pad W64.pad
  simp only [append_toList, beN_toList]
  have hl : m.data.toList.length = m.size := by rw [Array.length_toList]; rfl
  rw [hl, Nat.mul_comm 8 m.size]
  have hz : W64.padK m.size = padZeros m.size := by unfold W64.padK padZeros; omega
  rw [hz]
  simp [u8, zeros]

theorem foldl_compress64 (p : ByteArray) : ∀ (l : List Nat) (h : State),
    toVars64 (l.foldl (fun h k => compress h p (128 * k)) h) =
      l.foldl (fun H i => W64.compress H (W64.blockWord p.data.toList i)) (toVars64 h) := by
  intro l
  induction l with
  | nil => intro h; rfl
  | cons k l ih =>
    intro h
    simp only [List.foldl_cons]
    have hw : (fun j => word p (128 * k + 8 * j)) = W64.blockWord p.data.toList k := by
      funext j; rw [word64_eq]; rfl
    rw [ih, compress64_eq, hw]

theorem core_eq (iv : State) (l : List UInt64) (hl : W64.Vars.ofList l = toVars64 iv) (m : ByteArray) :
    toVars64 (core iv m) = W64.hashWords l m.data.toList := by
  unfold core W64.hashWords
  simp only
  rw [foldl_compress64, ← pad64_eq, hl]
  have hs : (pad m).size = (pad m).data.toList.length := by rw [Array.length_toList]; rfl
  rw [hs]

/-- **SHA-512 is FIPS 180-4's SHA-512**, for every message. -/
theorem sha512_eq (m : ByteArray) : (SHA512.hash512 m).data.toList = sha512 m.data.toList := by
  unfold hash512 sha512
  rw [← core_eq H512 _ (by rw [H512_eq]; rfl)]
  simp [digest512, beN_toList, toVars64, W64.Vars.toList]

/-- **SHA-384 is FIPS 180-4's SHA-384**, for every message. -/
theorem sha384_eq (m : ByteArray) : (SHA512.hash384 m).data.toList = sha384 m.data.toList := by
  unfold hash384 sha384
  rw [← core_eq H384 _ (by rw [H384_eq]; rfl)]
  simp [digest384, beN_toList, toVars64, W64.Vars.toList]

end S512

/-- The same statements as `ByteArray` equalities. -/
theorem sha256_bytes (m : ByteArray) : SHA256.hash m = ⟨(sha256 m.data.toList).toArray⟩ := by
  rw [← sha256_eq]
theorem sha384_bytes (m : ByteArray) : SHA512.hash384 m = ⟨(sha384 m.data.toList).toArray⟩ := by
  rw [← sha384_eq]
theorem sha512_bytes (m : ByteArray) : SHA512.hash512 m = ⟨(sha512 m.data.toList).toArray⟩ := by
  rw [← sha512_eq]

end LeanTLS.Spec.SHA2Props
