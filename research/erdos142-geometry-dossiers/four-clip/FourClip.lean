import Mathlib

namespace FourClip

theorem volumes :
    (2 * 26251602 + 25651934 : ℕ) = 2 * 39077569 ∧
    (4 * 24 * 128 * 256^2 : ℕ) = 2 * 402653184 := by decide

/-- Exact threshold for a genuine improvement of the coefficient in dimension four. -/
theorem surpasses_reflected :
    (39077569 : ℕ)^3 * 1610612736^4 > 279703817^4 * 402653184^3 := by decide

/-- Costs in a lower chart transfer to the common doubled frequencies. -/
theorem frequency_cost {G : Type*} [SeminormedAddCommGroup G] (x : G) :
    ‖x+x‖^2 ≤ 4 * ‖x‖^2 := by
  have h := norm_add_le x x
  nlinarith [mul_nonneg (show 0 ≤ 2*‖x‖-‖x+x‖ by linarith)
    (show 0 ≤ 2*‖x‖+‖x+x‖ by positivity)]

theorem nested_coeffs (a b c u v w : ℝ) :
    a^2/20*(u^2/16+b^2*v^2/1280+b^2*c^2*w^2/153600) =
      a^2*u^2/320+a^2*b^2*v^2/25600+a^2*b^2*c^2*w^2/3072000 := by ring

/-- An upward outer midpoint can only see pairs of lower slabs born by h. -/
theorem birth_filter (i j h a b v : ℝ) (hi : i < a) (hj : j < b)
    (hm : a+b=v) (hh : v<h+1) : i+j<h+1 := by linarith

#print axioms volumes
#print axioms surpasses_reflected
#print axioms frequency_cost
#print axioms nested_coeffs
#print axioms birth_filter
end FourClip
