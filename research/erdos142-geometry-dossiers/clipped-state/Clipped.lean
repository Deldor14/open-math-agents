import Mathlib
namespace Clipped

theorem upward_roles_at_equal_state (x y z p : ℝ) (hx : p<x) (hz : p<z) (ht : y<3/4+p) (hc : x+z=2*y-1) :
    1/2+p<y ∧ x<1/2+p ∧ z<1/2+p := by exact ⟨by linarith, by linarith, by linarith⟩

theorem low_center_gap (x y z l m n e : ℝ) (hx : l+e≤x) (hz : n+e≤z) (hy : y≤1/2+m-e) (hc : x+z=2*y-1) :
    4*e≤2*m-l-n := by linarith

theorem high_endpoint_gap (x y z l m n e : ℝ) (hx : 1/2+l+e≤x) (hz : n+e≤z) (hy : y≤3/4+m-e) (hc : x+z=2*y-1) :
    4*e≤2*m-l-n := by linarith

theorem clipped_update (s : ℝ) (h : 135/472 ≤ s) :
    -(17/100)*s+2*(27/40)*max 0 (min (s-1/4) (17*s/135))=0 := by
  rw [min_eq_right (by linarith : 17*s/135 ≤ s-1/4), max_eq_right (by linarith : 0≤17*s/135)]; ring
#print axioms upward_roles_at_equal_state
#print axioms low_center_gap
#print axioms high_endpoint_gap
#print axioms clipped_update
end Clipped
