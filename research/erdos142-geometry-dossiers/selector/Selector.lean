import Mathlib
namespace Selector

theorem lower_time (x y z : ℝ) (h : x+y+z=1/2) : 2*x+2*y+2*z=1 := by linarith

theorem mixed_time (x y z : ℝ) (h : x+z=2*y-1) : 2*x+2*z+(3-4*y)=1 := by linarith

theorem reset_mass : ((1/2:ℝ)-1/6)=1/3 := by norm_num

theorem grid_offset (i j k target : ℤ) (a b c : ℝ)
    (ha : 0<a ∧ a<1) (hb : 0<b ∧ b<1) (hc : 0<c ∧ c<1)
    (h : (i:ℝ)+j+k+a+b+c=target) : i+j+k=target-1 ∨ i+j+k=target-2 := by
  have he : 0 < (target:ℝ)-i-j-k := by linarith
  have hf : (target:ℝ)-i-j-k < 3 := by linarith
  have he' : 0 < target-i-j-k := by exact_mod_cast he
  have hf' : target-i-j-k < 3 := by exact_mod_cast hf
  omega

#print axioms lower_time
#print axioms mixed_time
#print axioms reset_mass
#print axioms grid_offset
end Selector
