import Mathlib
namespace TerminalSections

theorem unchanged_endpoints (x y z T : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hy : y < T) (hs : x+z=2*y-1) : x < 2*T-1 ∧ z < 2*T-1 := by
  constructor <;> linarith

/-- Two endpoints in the upper half of the visible lower prefix cannot obstruct a center. -/
theorem one_short_partner (x y z T : ℝ) (hy : y<T) (hs : x+z=2*y-1) :
    x<T-1/2 ∨ z<T-1/2 := by
  by_contra! bad
  linarith

theorem density : (8*1731729481+6666647762 : ℚ)/(4*51539607552) =
    10260241805/103079215104 := by norm_num

#print axioms unchanged_endpoints
#print axioms one_short_partner
#print axioms density
end TerminalSections
