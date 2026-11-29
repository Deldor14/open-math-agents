import Mathlib

namespace ConditionalSections

theorem lower_endpoints (x y z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hy : y < 3/4) (h : x+z=2*y-1) : x<1/2 ∧ z<1/2 := by constructor <;> linarith

/-- Both endpoints precede a previously constructed prefix in one extension layer. -/
theorem preceding_layer (x y z T : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hy : y < (1+T)/2) (h : x+z=2*y-1) : x<T ∧ z<T := by constructor <;> linarith

/-- Lower box indices whose real sum belongs to the doubled centre bin. -/
theorem three_levels (a b i : ℤ) (x z y : ℝ)
    (hx : a < x ∧ x < a+1) (hz : b < z ∧ z < b+1)
    (hy : i < y ∧ y < i+1) (h : x+z=2*y) :
    a+b=2*i-1 ∨ a+b=2*i ∨ a+b=2*i+1 := by
  have lo : (2*i-2 : ℤ) < a+b := by
    exact_mod_cast (show (2*(i:ℝ)-2)<(a:ℝ)+b by linarith)
  have hi : a+b < (2*i+2 : ℤ) := by
    exact_mod_cast (show (a:ℝ)+b<2*(i:ℝ)+2 by linarith)
  omega

theorem density : (8*1731729481+6635017434 : ℚ)/(4*51539607552) =
    10244426641/103079215104 := by norm_num

#print axioms lower_endpoints
#print axioms preceding_layer
#print axioms three_levels
#print axioms density
end ConditionalSections
