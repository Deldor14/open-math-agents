import Mathlib
namespace SuccessorRate

theorem primitive_difference (u t h l r : ℝ) :
    (u+2*h*l*t+(r-l)*t^2)-u = t*(2*h*l+t*(r-l)) := by ring

theorem nodal_to_low (T f lambda delta : ℝ) (hn : lambda*f+delta ≤ T)
    (he : 0 ≤ delta) : lambda*f ≤ T := by linarith

theorem cap_parameters :
    (0:ℝ)<539/800 ∧ 2*|(-339/2000:ℝ)|<1 ∧
    0<339/2000/(2*(539/800:ℝ)) ∧ 339/2000/(2*(539/800:ℝ))<1 := by norm_num

theorem interpolation_barrier (x h : ℝ) : x*(h-x)/2 ≤ h^2/8 := by
  nlinarith [sq_nonneg (2*x-h)]

#print axioms primitive_difference
#print axioms nodal_to_low
#print axioms cap_parameters
#print axioms interpolation_barrier
end SuccessorRate
