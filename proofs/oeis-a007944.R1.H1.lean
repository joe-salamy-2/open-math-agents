import OMAReductions.R_oeis_a007944_R1

-- Step oeis-a007944.R1.H1: hypothesis H1 of reduction oeis-a007944.R1
-- Goldbach for every even m with 6 <= m <= 10000, i.e. every such m is a sum of two primes.
-- Certificate adapted from the merged proof of GoldbachConjecture.goldbach.R1.H1 (reduction
-- GoldbachConjecture.goldbach.R1, credit @marcusbuffett): trial division with fuel, a search for
-- the smaller summand, and ten kernel checks of 500 consecutive even numbers each.

namespace A007944H1.PS

/-- Trial division with fuel: `q` has no divisor `m` with `d ≤ m` and `m * m ≤ q`. -/
def tdiv : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, d, q => if q < d * d then true else if q % d = 0 then false else tdiv f (d + 1) q

theorem tdiv_spec : ∀ (f d q : ℕ), tdiv f d q = true → 2 ≤ q →
    (∀ m, 2 ≤ m → m < d → ¬ m ∣ q) → q.Prime := by
  intro f
  induction f with
  | zero =>
    intro d q h
    simp [tdiv] at h
  | succ f ih =>
    intro d q h hq hm
    rw [tdiv] at h
    split_ifs at h with h1 h2
    · rw [Nat.prime_def_le_sqrt]
      refine ⟨hq, fun m hm1 hm2 => hm m hm1 ?_⟩
      have h3 : m * m ≤ q := Nat.le_sqrt.mp hm2
      by_contra hc
      have hc' : d ≤ m := Nat.le_of_not_lt hc
      have h4 : d * d ≤ m * m := Nat.mul_le_mul hc' hc'
      omega
    · refine ih (d + 1) q h hq (fun m hm1 hm2 => ?_)
      rcases Nat.lt_succ_iff_lt_or_eq.mp hm2 with hlt | rfl
      · exact hm m hm1 hlt
      · intro hdvd
        exact h2 (Nat.mod_eq_zero_of_dvd hdvd)

/-- A kernel-friendly primality test. -/
def isP (q : ℕ) : Bool := decide (2 ≤ q) && tdiv q 2 q

theorem isP_spec (q : ℕ) (h : isP q = true) : q.Prime := by
  rw [isP, Bool.and_eq_true, decide_eq_true_eq] at h
  exact tdiv_spec q 2 q h.2 h.1 (fun m h1 h2 => by omega)

end A007944H1.PS

namespace A007944H1.Gold

open A007944H1.PS

/-- Search for a prime `p' ≥ p` (within fuel) with `n - p'` prime. -/
def gold : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => false
  | f + 1, p, n => (decide (p ≤ n) && isP p && isP (n - p)) || gold f (p + 1) n

theorem gold_spec : ∀ (f p n : ℕ), gold f p n = true → ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a + b := by
  intro f
  induction f with
  | zero =>
    intro p n h
    simp [gold] at h
  | succ f ih =>
    intro p n h
    rw [gold, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨p, n - p, isP_spec p h.1.2, isP_spec (n - p) h.2, by omega⟩
    · exact ih (p + 1) n h

/-- All of `n, n + 2, ..., n + 2 (c - 1)` pass the search. -/
def goldAll : ℕ → ℕ → Bool
  | 0, _ => true
  | c + 1, n => gold 400 2 n && goldAll c (n + 2)

theorem goldAll_spec : ∀ (c n : ℕ), goldAll c n = true → ∀ i, i < c →
    ∃ a b, a.Prime ∧ b.Prime ∧ n + 2 * i = a + b := by
  intro c
  induction c with
  | zero =>
    intro n _ i hi
    omega
  | succ c ih =>
    intro n h i hi
    rw [goldAll, Bool.and_eq_true] at h
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact gold_spec 400 2 n h.1
    · obtain ⟨a, b, ha, hb, hab⟩ := ih (n + 2) h.2 (i - 1) (by omega)
      exact ⟨a, b, ha, hb, by omega⟩

theorem t0 : goldAll 500 4 = true := by decide +kernel
theorem t1 : goldAll 500 1004 = true := by decide +kernel
theorem t2 : goldAll 500 2004 = true := by decide +kernel
theorem t3 : goldAll 500 3004 = true := by decide +kernel
theorem t4 : goldAll 500 4004 = true := by decide +kernel
theorem t5 : goldAll 500 5004 = true := by decide +kernel
theorem t6 : goldAll 500 6004 = true := by decide +kernel
theorem t7 : goldAll 500 7004 = true := by decide +kernel
theorem t8 : goldAll 500 8004 = true := by decide +kernel
theorem t9 : goldAll 499 9004 = true := by decide +kernel

theorem range (n : ℕ) (h2 : 2 < n) (he : Even n) (hN : n ≤ 10000) :
    ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ n = a + b := by
  obtain ⟨m, hm⟩ := he
  have hi : ∃ i, n = 4 + 2 * i := ⟨m - 2, by omega⟩
  obtain ⟨i, rfl⟩ := hi
  by_cases g0 : i < 500
  · obtain ⟨a, b, ha, hb, hab⟩ := goldAll_spec _ _ t0 (i - 0) (by omega)
    exact ⟨a, b, ha, hb, by omega⟩
  by_cases g1 : i < 1000
  · obtain ⟨a, b, ha, hb, hab⟩ := goldAll_spec _ _ t1 (i - 500) (by omega)
    exact ⟨a, b, ha, hb, by omega⟩
  by_cases g2 : i < 1500
  · obtain ⟨a, b, ha, hb, hab⟩ := goldAll_spec _ _ t2 (i - 1000) (by omega)
    exact ⟨a, b, ha, hb, by omega⟩
  by_cases g3 : i < 2000
  · obtain ⟨a, b, ha, hb, hab⟩ := goldAll_spec _ _ t3 (i - 1500) (by omega)
    exact ⟨a, b, ha, hb, by omega⟩
  by_cases g4 : i < 2500
  · obtain ⟨a, b, ha, hb, hab⟩ := goldAll_spec _ _ t4 (i - 2000) (by omega)
    exact ⟨a, b, ha, hb, by omega⟩
  by_cases g5 : i < 3000
  · obtain ⟨a, b, ha, hb, hab⟩ := goldAll_spec _ _ t5 (i - 2500) (by omega)
    exact ⟨a, b, ha, hb, by omega⟩
  by_cases g6 : i < 3500
  · obtain ⟨a, b, ha, hb, hab⟩ := goldAll_spec _ _ t6 (i - 3000) (by omega)
    exact ⟨a, b, ha, hb, by omega⟩
  by_cases g7 : i < 4000
  · obtain ⟨a, b, ha, hb, hab⟩ := goldAll_spec _ _ t7 (i - 3500) (by omega)
    exact ⟨a, b, ha, hb, by omega⟩
  by_cases g8 : i < 4500
  · obtain ⟨a, b, ha, hb, hab⟩ := goldAll_spec _ _ t8 (i - 4000) (by omega)
    exact ⟨a, b, ha, hb, by omega⟩
  obtain ⟨a, b, ha, hb, hab⟩ := goldAll_spec _ _ t9 (i - 4500) (by omega)
  exact ⟨a, b, ha, hb, by omega⟩

end A007944H1.Gold



namespace A007944H1

theorem range6 (n : ℕ) (h6 : 6 ≤ n) (he : Even n) (hN : n ≤ 10000) :
    ∃ a b : ℕ, Nat.Prime a ∧ Nat.Prime b ∧ n = a + b :=
  A007944H1.Gold.range n (by omega) he hN

end A007944H1

theorem OMA.solution : OMA.R_oeis_a007944_R1.H1 := by
  intro m hm6 hme hmle
  obtain ⟨a, b, ha, hb, hab⟩ := A007944H1.range6 m hm6 hme hmle
  exact ⟨a, b, ha, hb, hab.symm⟩
