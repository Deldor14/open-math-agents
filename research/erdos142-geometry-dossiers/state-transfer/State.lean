import Mathlib
namespace StateRecursion
noncomputable def step (w g h u z : ℝ) := w*(u-1/3)+g*h*z

theorem low_target (w g a b c x y z : ℝ) (hp : a+b+c=1) (hs : x+y+z=0) :
    step w g 1 a x+step w g 1 b y+step w g 1 c z=0 := by
  rw [show c=1-a-b by linarith, show z= -x-y by linarith]; unfold step; ring

theorem carry (w g a b c x y z : ℝ) (hp : a+b+c=1) (hs : x+y=2*z) :
    step w g 1 a x+step w g 1 b y+step w g (-2) c z=0 := by
  rw [show c=1-a-b by linarith,show y=2*z-x by linarith]; unfold step; ring

theorem preserve_midpoint (w g h a b c x y z : ℝ) (hu : a+b=2*c) (hz : x+y=2*z) :
    step w g h a x+step w g h b y=2*step w g h c z := by
  rw [show b=2*c-a by linarith,show y=2*z-x by linarith]; unfold step; ring

theorem state_interval (h u z : ℝ) (hh : h=1 ∨ h= -2) (hu : 0≤u ∧ u≤1) (hz : -(1/4)≤z ∧ z≤1/2) :
    -(1/4) ≤ step (61/96) (-4/125) h u z ∧ step (61/96) (-4/125) h u z ≤ 1/2 := by
  rcases hh with rfl|rfl <;> unfold step <;> constructor <;> linarith
#print axioms low_target
#print axioms carry
#print axioms preserve_midpoint
#print axioms state_interval
end StateRecursion
