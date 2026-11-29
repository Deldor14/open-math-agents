import Mathlib
namespace OptimalMargins

theorem tail_budget (s b : ℝ) (hs : 0 < s) (hu : s ≤ 1/4)
    (hb : b = s^2/16) : 2*b/(1-b) ≤ s^2/4 := by
  have hh : s^2 ≤ 1 := by nlinarith [sq_nonneg (1-s), mul_nonneg hs.le (show 0 ≤ 1-s by linarith)]
  have hd : 0 < 1-b := by nlinarith
  rw [div_le_iff₀ hd]
  rw [hb]
  nlinarith [mul_nonneg (sq_nonneg s) (show 0 ≤ 1-s^2 by linarith)]

#print axioms tail_budget
end OptimalMargins
