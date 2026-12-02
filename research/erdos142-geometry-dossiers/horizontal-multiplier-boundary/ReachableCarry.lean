import Mathlib

namespace ReachableCarry

/-- Two instances of the same direct-direct-reflected carry extend a known
linear law from zero and a half input to the whole input. -/
theorem extend_from_half (F : ℝ → ℝ) (a x : ℝ)
    (zero : F 0 = 0) (half : F (x / 2) = a * (x / 2))
    (mixed : F x + F 0 + F (-x) = 0)
    (diagonal : F (x / 2) + F (x / 2) + F (-x) = 0) :
    F x = a * x := by linarith

theorem reflected_law (F : ℝ → ℝ) (a x : ℝ)
    (hx : F x = a * x) (carry : F x + F x + F (-2*x) = 0) :
    F (-2*x) = a * (-2*x) := by linarith

/-- The extra penalty for the unconstrained upper tail interpolates from
vertices for each independent positive magnitude. -/
theorem positive_part_chord (u v t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    max 0 ((1-t)*u + t*v) ≤ (1-t)*max 0 u + t*max 0 v := by
  apply max_le
  · positivity
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_right 0 u) (by linarith))
        (mul_le_mul_of_nonneg_left (le_max_right 0 v) ht)

#print axioms extend_from_half
#print axioms reflected_law
#print axioms positive_part_chord
end ReachableCarry
