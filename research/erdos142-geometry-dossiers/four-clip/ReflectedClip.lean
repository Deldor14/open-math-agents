import Mathlib

namespace ReflectedClip

/-- The reflected, doubled coordinates send torus midpoints to torus midpoints. -/
theorem reflected_midpoint {G : Type*} [AddCommGroup G] (x y z a : G)
    (h : x + z = y + y) :
    (a - (x+x)) + (a - (z+z)) = (a - (y+y)) + (a - (y+y)) := by
  have hh : (x+x)+(z+z)=(y+y)+(y+y) := by
    calc
      _ = (x+z)+(x+z) := by abel
      _ = _ := by rw [h]
  calc
    _ = (a+a)-((x+x)+(z+z)) := by abel
    _ = _ := by rw [hh]; abel

/-- A doubled difference has at most twice the norm of the old one. -/
theorem double_cost {G : Type*} [SeminormedAddCommGroup G] (x : G) :
    ‖x+x‖^2 / 4 ≤ ‖x‖^2 := by
  have h := norm_add_le x x
  have hn := norm_nonneg (x+x)
  have hp := norm_nonneg x
  nlinarith [mul_nonneg (show 0 ≤ 2*‖x‖-‖x+x‖ by linarith)
    (show 0 ≤ 2*‖x‖+‖x+x‖ by linarith)]

/-- Reflection reverses open-bin endpoints. Coordinates are in grid units. -/
theorem reflected_bin (a p x : ℝ) (h : p < x) (h' : x < p+1) :
    a-p-1 < a-x ∧ a-x < (a-p-1)+1 := by constructor <;> linarith

theorem count_gain : 2*98713058+82277701 = 279703817 ∧
    4*96*2048^2 = 1610612736 ∧ 82277701-75594412=6683289 := by decide

#print axioms reflected_midpoint
#print axioms double_cost
#print axioms reflected_bin
#print axioms count_gain
end ReflectedClip
