import Mathlib
namespace Correlated

noncomputable def cut (w u : ℝ) : ℝ := 1/2 + w*(u-1/3)

theorem first_sum (w x y z : ℝ) (h : x+y+z=1) : cut w x+cut w y+cut w z=3/2 := by
  unfold cut; rw [show z=1-x-y by linarith]; ring

theorem three_low (w t u v r x y z : ℝ) (hs : x+y+z=1) (hu : u+v+r=1) :
    (cut w x+t*(u-1/3))+(cut w y+t*(v-1/3))+(cut w z+t*(r-1/3))=3/2 := by
  have hh:=first_sum w x y z hs; rw [show r=1-u-v by linarith]; linarith only [hh]

theorem inner_carry (w t u v r x y z : ℝ) (hs : x+y+z=1) (hu : u+v=2*r) :
    (cut w x+t*(u-1/3))+(cut w y+t*(v-1/3))+(cut w z-2*t*(r-1/3))=3/2 := by
  have hh:=first_sum w x y z hs; rw [show v=2*r-u by linarith]; linarith only [hh]

#print axioms first_sum
#print axioms three_low
#print axioms inner_carry
end Correlated
