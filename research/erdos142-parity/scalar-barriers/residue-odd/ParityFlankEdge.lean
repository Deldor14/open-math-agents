import Mathlib.Tactic
namespace ParityFlankEdge
open Finset
/-- In a triangular coefficient identity, all lower odd-even differences
vanish before the single forced correction at the centre. -/
theorem first_edge {R : Type*} [Ring R] (n : Nat) (u v : Nat → R) (e : R)
    (h : ∀ t≤n, v t + (∑ j ∈ range t, u (t-j)*v j) +
      (if t=n then e else 0) = 0) :
    ∀ t≤n, v t = if t=n then -e else 0 := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
    intro ht
    have low : (∑ j ∈ range t, u (t-j)*v j) = 0 := by
      apply sum_eq_zero
      intro j hj
      have hj' := mem_range.mp hj
      rw [ih j hj' (by omega), if_neg (by omega : j≠n), mul_zero]
    have eq := h t ht
    rw [low, add_zero] at eq
    by_cases he : t=n
    · simpa [he] using eq_neg_of_add_eq_zero_left eq
    · simpa [he] using eq
theorem central_sign (c : ZMod 5) (hc : c=0 ∨ c=1) :
    (1-c)-c=1 ∨ (1-c)-c= -1 := by rcases hc with h|h <;> subst c <;> decide
#print axioms first_edge
#print axioms central_sign
end ParityFlankEdge
