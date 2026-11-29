import Mathlib

namespace RefinedBlock

theorem counts : (2:ℕ)*1731729481+1645739847 = 5109198809 ∧
    4*48*256*1024^2 = (51539607552:ℕ) := by decide

theorem strict_density_gain :
    (5109198809:ℚ)/51539607552 > 39077569/402653184 := by norm_num

theorem affine_exclusion (x y z u v h : ℝ) (hs : u+v=h)
    (hx : x < 12289+4093*u) (hy : y < 12289+4093*v)
    (hz : z < 16382-4093*h) : x+y+z < 10*4096 := by linarith

theorem birth_test (i j h : ℕ) (x z c : ℝ)
    (hx : (i:ℝ) ≤ x) (hz : (j:ℝ) ≤ z) (hs : x+z=c) (hm : c < h+1) :
    i+j ≤ h := by
  by_contra! bad
  have t : (h:ℝ)+1 ≤ (i:ℝ)+j := by exact_mod_cast bad
  linarith

#print axioms counts
#print axioms strict_density_gain
#print axioms affine_exclusion
#print axioms birth_test
end RefinedBlock
