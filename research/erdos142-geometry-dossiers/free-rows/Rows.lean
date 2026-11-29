import Mathlib
namespace FreeRows

theorem quarter_conflict (a c : ℝ) (ha : a ≠ 0)
    (diag : c = -2*a) (mixed : a = c) : False := by
  apply ha
  linarith

theorem center_and_endpoint_gap (x y z p t : ℝ)
    (hx : p < x) (hz : p < z) (hy : y < t) (carry : x+z=2*y-1) :
    1/2+p < y ∧ x < 2*t-1-p := by
  constructor <;> linarith

theorem third_depth (h : ℝ) (hh : 0 ≤ h) :
    (195/1000 : ℝ)*h ≤ (580550/1000000 : ℝ)^3*h := by
  exact mul_le_mul_of_nonneg_right (by norm_num) hh

theorem propagate (r : ℝ) (hr : 0 ≤ r) (M : ℕ → ℝ)
    (h0 : M 0 ≤ r^3) (hs : ∀ n, M (n+1) ≤ r*M n) :
    ∀ n, M n ≤ r^(n+3) := by
  intro n
  induction n with
  | zero => simpa using h0
  | succ n ih =>
    calc
      M (n+1) ≤ r*M n := hs n
      _ ≤ r*r^(n+3) := mul_le_mul_of_nonneg_left ih hr
      _ = r^(n+1+3) := by rw [show n+1+3 = (n+3)+1 by omega, pow_succ]; ring

#print axioms quarter_conflict
#print axioms center_and_endpoint_gap
#print axioms third_depth
#print axioms propagate
end FreeRows
