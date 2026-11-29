import Mathlib
namespace StateRigidity

theorem direct_cancel (A B s t u x y z : ℝ) (hs : s+t+u=0)
    (hy : x+y+z=1/2) :
    (A*s+B*(x-1/6))+(A*t+B*(y-1/6))+(A*u+B*(z-1/6))=0 := by
  linear_combination A*hs + B*hy

theorem carry_cancel (A B s x y z : ℝ) (h : x+z=2*y-1) :
    (A*s+B*(x-1/6))+(A*s+B*(z-1/6))+(-2*A*s+B*(4/3-2*y))=0 := by
  linear_combination B*h

theorem partner_cap (s y : ℝ) (h : s-1/2<y) :
    (1/2-y)/2 < 1/2-s/2 := by linarith

#print axioms direct_cancel
#print axioms carry_cancel
#print axioms partner_cap
end StateRigidity
