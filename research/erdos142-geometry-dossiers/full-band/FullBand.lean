import Mathlib

namespace FullBand

theorem lower_times (t : ℝ) : t+t=2*(1/2+t)-1 := by ring
theorem mixed_times (t : ℝ) : t+(1/2+t)=2*(3/4+t)-1 := by ring

theorem mixed_chart {G : Type*} [AddCommGroup G] (x z q α : G) :
    (x+z=q+q) ↔ x+z+(α-(q+q))=α := by
  constructor
  · intro h; rw [h]; abel
  · intro h
    calc
      x+z = (x+z+(α-(q+q))) - α + (q+q) := by abel
      _ = q+q := by rw [h]; abel

theorem deficit (a b : ℝ) (hb : 0≤b) (hw : 1/2≤2*a+b) : 1/4≤a+b := by linarith

#print axioms lower_times
#print axioms mixed_times
#print axioms mixed_chart
#print axioms deficit
end FullBand
