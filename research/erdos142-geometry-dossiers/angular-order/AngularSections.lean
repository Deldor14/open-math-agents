import Mathlib

namespace AngularSections

theorem common_frequency {G : Type*} [SeminormedAddCommGroup G]
    (x : G) (k d : ℕ) (hd : k * d = 64) :
    ‖(64 : ℕ) • x‖ ^ 2 ≤ (k : ℝ)^2 * ‖d • x‖ ^ 2 := by
  have h : ‖k • (d • x)‖ ≤ (k : ℝ) * ‖d • x‖ := norm_nsmul_le
  have he : k • (d • x) = (64 : ℕ) • x := by rw [← mul_smul, hd]
  rw [he] at h
  nlinarith [mul_nonneg (sub_nonneg.mpr h)
    (show 0 ≤ (k : ℝ) * ‖d • x‖ + ‖(64 : ℕ) • x‖ by positivity)]

theorem density : ((8 * 1731729481 + 6593045014 : ℚ) / (4 * 51539607552)) =
    3407813477/34359738368 := by norm_num

theorem strict_gain : (3407813477 : ℚ) / 34359738368 >
    5109198809 / 51539607552 := by norm_num

/-- The common half-circle chart has no nonordinary midpoints. -/
theorem ordinary (x y z : ℝ) (k : ℤ)
    (hx : 0 < x ∧ x < 1/2) (hy : 0 < y ∧ y < 1/2)
    (hz : 0 < z ∧ z < 1/2) (hs : x+z-2*y = k) : x+z=2*y := by
  have lo : (-1 : ℝ) < (k : ℝ) := by linarith
  have hi : (k : ℝ) < 1 := by linarith
  have l : (-1 : ℤ) < k := by exact_mod_cast lo
  have u : k < (1 : ℤ) := by exact_mod_cast hi
  have zero : k = 0 := by omega
  rw [zero] at hs
  push_cast at hs
  linarith

#print axioms common_frequency
#print axioms density
#print axioms strict_gain
#print axioms ordinary
end AngularSections
