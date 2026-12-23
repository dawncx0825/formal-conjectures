import FormalConjecturesUtil
open Nat Finset
namespace Erdos672
def Erdos672With (k l : ℕ) : Prop :=
  ∀ (s : Finset ℕ), s.card = k → ∀ n > 0, ∀ d > 0, n.gcd d = 1 →
    Set.IsAPOfLengthWith s k n d → ∀ q, ∏ i ∈ s, i ≠ q ^ l

theorem check672 (h : ∀ {a d k l : ℕ}, 0 < a → 0 < d → Nat.gcd a d = 1 → 4 ≤ k → 2 ≤ l → ∀ y : ℕ, (∏ i ∈ range k, (a + i*d)) ≠ y^l) :
    ¬ (∃ k ≥ 4, ∃ l > 1, ¬ Erdos672With k l) := by
  rintro ⟨k,hk,l,hl,bad⟩
  apply bad
  intro s _ n hn d hd hc hap q
  have hs : s = (range k).image (fun j => n + j*d) := by
    ext x
    change x ∈ (s : Set ℕ) ↔ _
    rw [hap.2]
    simp
  have hi : Set.InjOn (fun j : ℕ => n + j*d) ↑(range k) := by
    intro i _ j _ e
    exact Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel e)
  rw [hs, prod_image hi]
  exact h hn hd hc hk hl q
#print axioms check672
end Erdos672
