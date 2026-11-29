import Mathlib

namespace PhaseRepair

theorem row_correction (n d total : ℝ) (hn : 0 < n) :
    (n*d+total+total)/n - n*(2*total/n^2) = d := by
  field_simp
  ring

theorem quadratic_lower (x y z u : ℝ) (hhalf : 2*u ≤ 1)
    (hx : -u ≤ x) (hy : -u ≤ y) (hz : -u ≤ z) :
    1-3*u+3*u^2 ≤ 1+x+y+z+x*y+y*z+z*x := by
  have h₁ := mul_nonneg (by linarith : 0 ≤ x+u) (by linarith : 0 ≤ 1+y+z)
  have h₂ := mul_nonneg (by linarith : 0 ≤ y+u) (by linarith : 0 ≤ 1-u+z)
  have h₃ := mul_nonneg (by linarith : 0 ≤ z+u) (by linarith : 0 ≤ 1-2*u)
  nlinarith

theorem positive_margin :
    let u : ℚ := 671112507640559/1527056398949761
    let v : ℚ := 190659086165367442240240510739/2331901245573411628143801957121
    1-3*u+3*u^2-3*v > 157/10000 := by norm_num

theorem tent_separation (x y z a b c : ℝ)
    (hx : 1/2-x ≤ a) (hy : 1/2-y ≤ b) (hz : 1/2-z ≤ c)
    (hx' : 2*x-1 ≤ a) (hy' : 2*y-1 ≤ b) (hz' : 2*z-1 ≤ c)
    (ht : x+y+z ≤ 5/6 ∨ 11/6 ≤ x+y+z) : 2/3 ≤ a+b+c := by
  rcases ht with h | h <;> linarith

#print axioms row_correction
#print axioms quadratic_lower
#print axioms positive_margin
#print axioms tent_separation
end PhaseRepair
