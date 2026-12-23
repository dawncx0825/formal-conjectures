import FormalConjectures.ErdosProblems.«366»

/-! Deduce the two cube-full variant from the main negative answer. -/

theorem check366 (h : type_of% Erdos366.erdos_366) :
    type_of% Erdos366.erdos_366.variants.weaker := by
  rintro ⟨n, hn, h₁, h₂⟩
  apply h
  refine ⟨n, hn, ?_, h₂⟩
  intro p hp
  exact dvd_trans (pow_dvd_pow p (show 2 ≤ 3 by decide)) (h₁ p hp)

#print axioms check366
