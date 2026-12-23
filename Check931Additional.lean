import FormalConjectures.ErdosProblems.«931»

namespace Review931

-- Use the expanded binder syntax displayed in the external axiom log.
theorem checkExternal (h : ∀ k₁ : ℕ, ∀ k₂ ≥ 3, k₂ ≤ k₁ →
      { (n₁, n₂) | n₁ + k₁ ≤ n₂ ∧
        (∏ i ∈ Finset.Icc 1 k₁, (n₁ + i)).primeFactors =
        (∏ j ∈ Finset.Icc 1 k₂, (n₂ + j)).primeFactors }.Finite) :
    type_of% Erdos931.erdos_931 := h

theorem checkAdditional (h : type_of% Erdos931.erdos_931) :
    type_of% Erdos931.erdos_931.variants.additional_condition := by
  intro k₁ k₂ hk₂ hle
  apply (h k₁ k₂ hk₂ hle).subset
  rintro ⟨n₁, n₂⟩ ⟨hsep, _, heq⟩
  exact ⟨hsep, heq⟩

#print axioms checkExternal
#print axioms checkAdditional
end Review931
