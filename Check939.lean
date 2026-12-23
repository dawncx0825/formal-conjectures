import FormalConjectures.ErdosProblems.«939»

namespace Check939

open Erdos939

def sourceFull (r n : ℕ) : Prop := ∀ p ∈ n.primeFactors, p ^ r ∣ n

def sourceSums (r : ℕ) :=
  {S : Finset ℕ | S.card = r - 2 ∧ S.gcd id = 1 ∧ sourceFull r (∑ s ∈ S, s) ∧
    ∀ s ∈ S, 0 < s ∧ sourceFull r s}

theorem fromSource (h : ∀ (r : ℕ), 4 ≤ r → ((sourceSums r).Nonempty ↔ 5 ≤ r)) :
    type_of% erdos_939.variants.existence_iff := h

theorem byCases (h4 : ¬ (Erdos939Sums 4).Nonempty)
    (h5 : (Erdos939Sums 5).Nonempty)
    (h6 : type_of% erdos_939.variants.infinite_of_six_le) :
    type_of% erdos_939.variants.existence_iff := by
  intro r hr
  rcases eq_or_lt_of_le hr with h | h
  · subst r
    exact iff_of_false h4 (by decide)
  have hge : 5 ≤ r := h
  refine iff_of_true ?_ hge
  rcases eq_or_lt_of_le hge with h' | h'
  · subst r
    exact h5
  · exact (h6 r h').nonempty

#print axioms fromSource
#print axioms byCases

end Check939
