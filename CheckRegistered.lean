/-
Copyright 2025 The Formal Conjectures Authors.
SPDX-License-Identifier: Apache-2.0
Adapted from FormalConjectures/ErdosProblems/145.lean.
The proof that there are infinitely many squarefree numbers is inlined.
-/
import FormalConjectures.ErdosProblems.«145»
import FormalConjectures.ErdosProblems.«212»
import FormalConjectures.ErdosProblems.«1075»

/-! Compare the three external target statements to the upstream declarations.
The first comparison checks the whole family of nonnegative real exponents.
The other two checks compare the registered statements with the negations of the questions. -/

namespace StatementReview

open Filter
open scoped Topology

/-- Let $s_1 < s_2 < \cdots$ be the sequence of squarefree numbers. -/
noncomputable abbrev s (n : ℕ) : ℕ := Nat.nth Squarefree n

/-- Let $A(x)$ denote the set of indices $n$ for which $s_n \leq x$. -/
noncomputable abbrev A (x : ℝ) : Finset ℕ :=
  (Finset.Icc 0 ⌊x⌋₊).preimage s (Nat.nth_injective
    (show Set.Infinite {n : ℕ | Squarefree n} from
      Set.Infinite.mono (s := {n : ℕ | n.Prime})
        (fun _ hp ↦ hp.squarefree) Nat.infinite_setOfPred_prime)).injOn

theorem check145 (h : ∀ α ≥ (0 : ℝ), ∃ β : ℝ,
      atTop.Tendsto (fun x : ℝ ↦ 1 / x * ∑ n ∈ A x, (s (n + 1) - s n : ℝ) ^ α) (𝓝 β)) :
    type_of% Erdos145.erdos_145 := h

theorem check212 (h : ¬ ∃ u : Set ℂ, Dense u ∧ u.Pairwise fun c₁ c₂ => dist c₁ c₂ ∈ Set.range Rat.cast) :
    ¬ (type_of% Erdos212.erdos_212) := h

theorem check1075 (h : ¬ (∀ r : ℕ, 3 ≤ r → ∃ c : ℝ, (r : ℝ)⁻¹ ^ r < c ∧
    ∀ ε : ℝ, 0 < ε → ∃ m : ℕ → ℕ, Tendsto m atTop atTop ∧
      ∀ᶠ n : ℕ in atTop, ∀ H : Finset (Finset (Fin n)),
        H.IsUniform r → (1 + ε) * ((n : ℝ) / r) ^ r ≤ H.card →
          ∃ S : Finset (Fin n), S.card = m n ∧
            c * (S.card : ℝ) ^ r ≤ (H.hypergraphInduce S).card)) :
    ¬ (type_of% Erdos1075.erdos_1075) := h

#print axioms check1075
#print axioms check145
#print axioms check212
end StatementReview
