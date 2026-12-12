import LeanTLS.RSA
/-!
# Primality from Lucas / Pratt certificates

The field and group-order facts the elliptic-curve proofs need come down to one property of a
modulus `n`, `Fermat n`: every `z ≢ 0 (mod n)` has `z ^ (n - 1) ≡ 1 (mod n)`. With it,
`z ^ (n - 2)` is the inverse of `z` and there are no zero divisors mod `n`.

`fermat_of_lucas` (Lucas' theorem) derives `Fermat n` from a witness `a` with
`a ^ (n - 1) ≡ 1` and `a ^ ((n - 1) / q) ≢ 1` for every prime factor `q` of `n - 1`, given the
full factorization of `n - 1`: then the powers of `a` are `n - 1` distinct non-zero residues, so
they are all of them. `prime_of_fermat` turns `Fermat n` into `IsPrime n` (the usual definition),
so certificates can be chained (Pratt): `checkCerts` checks a list of certificates, each one's
prime factors being `2` or primes certified earlier in the list, and `checkCerts_sound` proves
that every certified number is prime and has the Fermat property. The checker runs in the
kernel (`decide +kernel`) on the certificates in `LeanTLS.Curve.Primes`.
-/
namespace LeanTLS.Pratt

/-- `n` is prime: `n ≥ 2` and its only divisors are `1` and `n`. -/
def IsPrime (n : Nat) : Prop := 2 ≤ n ∧ ∀ d, d ∣ n → d = 1 ∨ d = n

/-- Fermat's little theorem holds for the modulus `n`. -/
def Fermat (n : Nat) : Prop := ∀ z, z % n ≠ 0 → z ^ (n - 1) % n = 1

/-- `∏ q ^ e` over a factorization. -/
def prodPow : List (Nat × Nat) → Nat
  | [] => 1
  | (q, e) :: l => q ^ e * prodPow l

theorem isPrime_two : IsPrime 2 := by
  refine ⟨by decide, fun d hd => ?_⟩
  have := Nat.le_of_dvd (by decide) hd
  have h0 : d ≠ 0 := by rintro rfl; simp at hd
  omega

theorem pow_gcd_one {a n : Nat} (hn : 2 ≤ n) (x y : Nat) :
    a ^ x % n = 1 → a ^ y % n = 1 → a ^ Nat.gcd x y % n = 1 := by
  induction x, y using Nat.gcd.induction with
  | H0 y => intro _ h; simpa using h
  | H1 x y hx ih =>
    intro hx1 hy1
    rw [Nat.gcd_rec]
    apply ih _ hx1
    have hy : y = x * (y / x) + y % x := (Nat.div_add_mod y x).symm
    have h1 : (1 : Nat) % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [hy, Nat.pow_add, Nat.mul_mod, Nat.pow_mul, Nat.pow_mod, hx1, Nat.one_pow, h1,
      Nat.one_mul, Nat.mod_mod] at hy1
    exact hy1

theorem exists_factor_dvd : ∀ (l : List (Nat × Nat)), (∀ qe ∈ l, IsPrime qe.1) →
    ∀ c, c ∣ prodPow l → 1 < c → ∃ qe ∈ l, qe.1 ∣ c
  | [], _, c, hc, h1 => by
    simp only [prodPow, Nat.dvd_one] at hc; omega
  | (q, e) :: l, hp, c, hc, h1 => by
    by_cases hq : q ∣ c
    · exact ⟨(q, e), List.mem_cons_self .., hq⟩
    · have hcop : Nat.Coprime c q := by
        rcases (hp (q, e) (List.mem_cons_self ..)).2 _ (Nat.gcd_dvd_right c q) with h | h
        · exact h
        · have := Nat.gcd_dvd_left c q
          rw [h] at this
          exact absurd this hq
      have hc' : c ∣ prodPow l :=
        Nat.Coprime.dvd_of_dvd_mul_left (Nat.Coprime.pow_right e hcop) hc
      obtain ⟨qe, hm, hd⟩ := exists_factor_dvd l (fun qe h => hp qe (List.mem_cons_of_mem _ h)) c hc' h1
      exact ⟨qe, List.mem_cons_of_mem _ hm, hd⟩

/-- Pigeonhole: an injective map from `{0, …, N-1}` into a list has `N ≤` its length. -/
theorem pigeon (f : Nat → Nat) : ∀ (N : Nat) (S : List Nat),
    (∀ i j, i < N → j < N → f i = f j → i = j) → (∀ i, i < N → f i ∈ S) → N ≤ S.length
  | 0, _, _, _ => Nat.zero_le _
  | N + 1, S, hinj, hS => by
    have hm := hS N (by omega)
    have ih := pigeon f N (S.erase (f N)) (fun i j hi hj => hinj i j (by omega) (by omega))
      (fun i hi => (List.mem_erase_of_ne (fun h => by have := hinj i N (by omega) (by omega) h; omega)).2
        (hS i (by omega)))
    rw [List.length_erase_of_mem hm] at ih
    have : 0 < S.length := List.length_pos_of_mem hm
    omega

theorem mod_mul_congr {x y n : Nat} (c : Nat) (h : x % n = y % n) : x * c % n = y * c % n := by
  rw [Nat.mul_mod, h, ← Nat.mul_mod]

/-- **Lucas' theorem.** -/
theorem fermat_of_lucas (n a : Nat) (fs : List (Nat × Nat)) (hn : 2 ≤ n)
    (hprime : ∀ qe ∈ fs, IsPrime qe.1) (hprod : prodPow fs = n - 1)
    (ha : a ^ (n - 1) % n = 1) (hq : ∀ qe ∈ fs, a ^ ((n - 1) / qe.1) % n ≠ 1) : Fermat n := by
  -- the order of `a` is `n - 1`
  have hord : ∀ m, 0 < m → a ^ m % n = 1 → (n - 1) ∣ m := by
    intro m hm hm1
    have hg := pow_gcd_one hn m (n - 1) hm1 ha
    obtain ⟨c, hc⟩ := Nat.gcd_dvd_right m (n - 1)
    have hgpos : 0 < Nat.gcd m (n - 1) := Nat.gcd_pos_of_pos_left _ hm
    have hgm := Nat.gcd_dvd_left m (n - 1)
    generalize Nat.gcd m (n - 1) = g at hg hc hgpos hgm
    by_cases hc1 : c = 1
    · subst hc1
      rw [Nat.mul_one] at hc
      rw [hc]; exact hgm
    · have hc0 : c ≠ 0 := by rintro rfl; omega
      obtain ⟨qe, hmem, ⟨d, hd⟩⟩ := exists_factor_dvd fs hprime c ⟨g, by
        rw [hprod, hc, Nat.mul_comm]⟩ (by omega)
      have hq0 : 0 < qe.1 := by have := (hprime qe hmem).1; omega
      have hdiv : (n - 1) / qe.1 = g * d := by
        rw [hc, hd, ← Nat.mul_assoc, Nat.mul_comm _ qe.1, Nat.mul_assoc, Nat.mul_div_cancel_left _ hq0]
      have := hq qe hmem
      rw [hdiv, Nat.pow_mul, Nat.pow_mod, hg, Nat.one_pow, Nat.mod_eq_of_lt (by omega)] at this
      exact absurd rfl this
  have h1 : (1 : Nat) % n = 1 := Nat.mod_eq_of_lt (by omega)
  -- powers below `n - 1` are non-zero residues
  have hnz : ∀ i, i ≤ n - 1 → a ^ i % n ≠ 0 := by
    intro i hi h0
    have : a ^ (n - 1) % n = 0 := by
      have he : n - 1 = i + (n - 1 - i) := by omega
      rw [he, Nat.pow_add, Nat.mul_mod, h0, Nat.zero_mul, Nat.zero_mod]
    omega
  -- `a ^ (i+1)` for `i < n - 1` are pairwise distinct
  have hinj : ∀ i j, i < n - 1 → j < n - 1 → a ^ (i + 1) % n = a ^ (j + 1) % n → i = j := by
    have key : ∀ i j, i < j → j < n - 1 → a ^ (i + 1) % n = a ^ (j + 1) % n → False := by
      intro i j hij hj heq
      have hdj : a ^ (j - i) % n = 1 := by
        have e1 : a ^ (j - i) % n = a ^ (j - i) * a ^ (n - 1) % n := by
          rw [Nat.mul_mod, ha, Nat.mul_one, Nat.mod_mod]
        have e2 : a ^ (j - i) * a ^ (n - 1) = a ^ (j + 1) * a ^ (n - 2 - i) := by
          rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega
        have e3 : a ^ (i + 1) * a ^ (n - 2 - i) = a ^ (n - 1) := by
          rw [← Nat.pow_add]; congr 1; omega
        rw [e1, e2, mod_mul_congr _ heq.symm, e3, ha]
      have := Nat.le_of_dvd (by omega) (hord (j - i) (by omega) hdj)
      omega
    intro i j hi hj h
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact (key i j hlt hj h).elim
    · exact heq
    · exact (key j i hgt hi h.symm).elim
  -- so every non-zero residue is a power of `a`
  have hall : ∀ z, 0 < z → z < n → ∃ k, a ^ k % n = z := by
    intro z hz hzn
    apply Classical.byContradiction
    intro hne
    have hp := pigeon (fun i => a ^ (i + 1) % n) (n - 1) ((List.range' 1 (n - 1)).erase z) hinj
      (fun i hi => by
        refine (List.mem_erase_of_ne (fun h => hne ⟨i + 1, h⟩)).2 ?_
        rw [List.mem_range'_1]
        have := hnz (i + 1) (by omega)
        have := Nat.mod_lt (a ^ (i + 1)) (by omega : n > 0)
        omega)
    rw [List.length_erase_of_mem (by rw [List.mem_range'_1]; omega), List.length_range'] at hp
    omega
  intro z hz
  obtain ⟨k, hk⟩ := hall (z % n) (by omega) (Nat.mod_lt _ (by omega))
  rw [Nat.pow_mod, ← hk, ← Nat.pow_mod, ← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul, Nat.pow_mod, ha,
    Nat.one_pow, h1]

/-- A modulus with the Fermat property is prime. -/
theorem prime_of_fermat (n : Nat) (hn : 2 ≤ n) (h : Fermat n) : IsPrime n := by
  refine ⟨hn, fun d hd => ?_⟩
  have hd0 : d ≠ 0 := by rintro rfl; simp at hd; omega
  have hdn := Nat.le_of_dvd (by omega) hd
  by_cases h1 : d = 1
  · exact .inl h1
  by_cases h2 : d = n
  · exact .inr h2
  exfalso
  have hf := h d (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
  have hdp : d ∣ d ^ (n - 1) := by simpa using Nat.pow_dvd_pow d (show 1 ≤ n - 1 by omega)
  have : d ∣ d ^ (n - 1) % n := (Nat.dvd_mod_iff hd).2 hdp
  rw [hf] at this
  exact h1 (Nat.dvd_one.mp this)

/-! ## The checker -/

/-- A Lucas certificate: the number, a witness, and the factorization of `p - 1`. -/
structure Entry where
  p : Nat
  a : Nat
  fs : List (Nat × Nat)

/-- One certificate, with its prime factors among `known` (or `2`). -/
def entryOk (known : List Nat) (e : Entry) : Bool :=
  3 ≤ e.p && RSA.powMod e.a (e.p - 1) e.p == 1 && prodPow e.fs == e.p - 1 &&
    e.fs.all (fun qe => (qe.1 == 2 || known.contains qe.1) &&
      RSA.powMod e.a ((e.p - 1) / qe.1) e.p != 1)

/-- Check a list of certificates, each relying only on earlier ones. -/
def checkCerts : List Nat → List Entry → Bool
  | _, [] => true
  | known, e :: es => entryOk known e && checkCerts (e.p :: known) es

theorem entryOk_sound (known : List Nat) (e : Entry) (hk : ∀ q ∈ known, IsPrime q)
    (h : entryOk known e = true) : Fermat e.p ∧ IsPrime e.p := by
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    Bool.or_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq, RSA.powMod_eq] at h
  obtain ⟨⟨⟨h3, ha⟩, hprod⟩, hfs⟩ := h
  have hpr : ∀ qe ∈ e.fs, IsPrime qe.1 := by
    intro qe hm
    rcases (hfs qe hm).1 with h2 | h2
    · rw [h2]; exact isPrime_two
    · exact hk _ h2
  have hf := fermat_of_lucas e.p e.a e.fs (by omega) hpr hprod ha (fun qe hm => (hfs qe hm).2)
  exact ⟨hf, prime_of_fermat _ (by omega) hf⟩

theorem checkCerts_sound : ∀ (known : List Nat) (es : List Entry), (∀ q ∈ known, IsPrime q) →
    checkCerts known es = true → ∀ e ∈ es, Fermat e.p ∧ IsPrime e.p
  | _, [], _, _, e, he => by simp at he
  | known, e :: es, hk, h, e', he' => by
    simp only [checkCerts, Bool.and_eq_true] at h
    have h1 := entryOk_sound known e hk h.1
    rcases List.mem_cons.mp he' with rfl | hm
    · exact h1
    · exact checkCerts_sound (e.p :: known) es
        (fun q hq => by rcases List.mem_cons.mp hq with rfl | hq; exact h1.2; exact hk q hq) h.2 e' hm

end LeanTLS.Pratt
