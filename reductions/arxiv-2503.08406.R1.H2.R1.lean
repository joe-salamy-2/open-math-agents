import OMAReductions.R_arxiv_2503_08406_R1

-- Reduction arxiv-2503.08406.R1.H2.R1 of step arxiv-2503.08406.R1.H2
-- Credit: @joe-salamy-2
-- The conjecture is arXiv:2503.08406, Conjecture 1.4 (Frankl-Wang), open for s >= 3.
-- Frankl's k=3 Erdos Matching Theorem (same paper, Theorem 1.2) covers every n <= the first
-- n with n.choose 3 - (n-s).choose 3 > (3s+2).choose 3. What is left is the large-n regime,
-- where the Erdos Matching extremal family (all triples meeting a fixed s-set) has too many
-- edges but is killed by the 2-resilience hypothesis.

namespace OMA.R_arxiv_2503_08406_R1_H2_R1

open OMA.S_arxiv_2503_08406

-- The tight boundary case n = 3s+3: a special case of Frankl's Theorem 1.2 and the only
-- n where the two terms of that theorem meet. It needs no resilience.
def H1 : Prop :=
  ∀ (s : ℕ) (edges : Finset (Finset (Fin (3 * s + 3)))),
    (∀ e ∈ edges, e.card = 3) →
    HasMatchingNumber edges s →
    edges.card ≤ (3 * s + 2).choose 3

-- Frankl's Theorem 1.2 in the range where its second term does not exceed the target.
def H2 : Prop :=
  ∀ (n s : ℕ) (edges : Finset (Finset (Fin n))),
    2 ≤ s →
    3 * s + 4 ≤ n →
    n.choose 3 - (n - s).choose 3 ≤ (3 * s + 2).choose 3 →
    (∀ e ∈ edges, e.card = 3) →
    HasMatchingNumber edges s →
    edges.card ≤ (3 * s + 2).choose 3

-- The large-n regime: here the Erdos Matching extremal family is not 2-resilient.
def H3 : Prop :=
  ∀ (n s : ℕ) (edges : Finset (Finset (Fin n))),
    2 ≤ s →
    3 * s + 4 ≤ n →
    (3 * s + 2).choose 3 < n.choose 3 - (n - s).choose 3 →
    (∀ e ∈ edges, e.card = 3) →
    HasMatchingNumber edges s →
    IsResilient edges s →
    edges.card ≤ (3 * s + 2).choose 3

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2503_08406_R1.H2 := by
  intro h1 h2 h3 n s edges hs2 hn hcard hmatch hres
  rcases eq_or_lt_of_le hn with hn3 | hn4
  · subst hn3
    exact h1 s edges hcard hmatch
  · have hn4' : 3 * s + 4 ≤ n := by omega
    by_cases hle : n.choose 3 - (n - s).choose 3 ≤ (3 * s + 2).choose 3
    · exact h2 n s edges hs2 hn4' hle hcard hmatch
    · exact h3 n s edges hs2 hn4' (lt_of_not_ge hle) hcard hmatch hres

end OMA.R_arxiv_2503_08406_R1_H2_R1
