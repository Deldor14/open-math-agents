import Mathlib
namespace MovingState
noncomputable def disp (x : ℝ) := max 0 (x-15/64)/4

theorem midpoint_disp (x y z : ℝ) (h : x+z=2*y) : 2*disp y≤disp x+disp z := by
  unfold disp; rcases le_total (y-15/64) 0 with hy|hy
  · rw [max_eq_left hy]; linarith [le_max_left (0:ℝ) (x-15/64),le_max_left (0:ℝ) (z-15/64)]
  · rw [max_eq_right hy]; linarith [le_max_right (0:ℝ) (x-15/64),le_max_right (0:ℝ) (z-15/64)]

theorem target_all_low (x y z l m n : ℝ) (hl : l<x) (hm : m<y) (hn : n<z) (h : x+y+z=1/2) (hp : 0≤l+m+n) :
    x<1/2+l ∧ y<1/2+m ∧ z<1/2+n := by exact ⟨by linarith, by linarith, by linarith⟩

theorem upward_roles (x y z l m n : ℝ) (hl : l<x) (hn : n<z) (top : y<3/4+m) (h : x+z=2*y-1) (hj : 2*m≤l+n) :
    1/2+m<y ∧ x<1/2+l ∧ z<1/2+n := by exact ⟨by linarith, by linarith, by linarith⟩

theorem differing_charts (x z p r e : ℝ) (hx : x-p≤1/2-e) (hz : 1/2+e≤z-r) : 2*e≤(z-x)+(p-r) := by linarith
#print axioms midpoint_disp
#print axioms target_all_low
#print axioms upward_roles
#print axioms differing_charts
end MovingState
