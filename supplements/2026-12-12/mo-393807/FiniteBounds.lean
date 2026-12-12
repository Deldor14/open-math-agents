import FiniteTargets
import Strong
import Guard
open Finset Real
namespace Recovery

lemma cutoff (n K a b : ℕ) (hn : 2 ≤ n) (hb : 0 < b) (ha : b ≤ a)
    (pow : 2^K*b^n < a^n) (gap : 4*a^2*(a-b) < 9*n*b^3) :
    Need n (K+1) := by
  intro k M ok spanM
  by_contra! h
  have H := (strong n k hn M ok spanM).1
  let t := exp ((k : ℝ) * log 2 / n)
  have ht : 0 < t := exp_pos _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have eq : t ^ n = (2:ℝ)^k := by
    unfold t
    rw [← exp_nat_mul, mul_div_cancel₀ _ hn'.ne', exp_nat_mul,
      exp_log (by norm_num : (0:ℝ) < 2)]
  have lt : (t*b)^n < (a:ℝ)^n := by
    rw [mul_pow, eq]
    have cut : 2^k*b^n < a^n :=
      lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide : 0 < 2)
        (show k ≤ K by omega))) pow
    exact_mod_cast cut
  have lim : t*b < (a:ℝ) := by
    by_contra! neg
    exact lt.not_ge (pow_le_pow_left₀ (by positivity) neg _)
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have ha' : (b:ℝ) ≤ a := by exact_mod_cast ha
  have top : 4*(a:ℝ)^2*(a-b) < 9*n*(b:ℝ)^3 := by exact_mod_cast gap
  have compare : 4*(t*b)^2*(t*b-b) ≤ 4*(a:ℝ)^2*(a-b) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_right lim.le _) (by positivity : 0 ≤ 4*(t*b)^2)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) lim.le 2) (by norm_num : (0:ℝ) ≤ 4)) (sub_nonneg.mpr ha'))
  change 9*(n:ℝ) ≤ 4*t^2*(t-1) at H
  linarith [mul_le_mul_of_nonneg_right H (pow_nonneg hb'.le 3)]

set_option exponentiation.threshold 4096 in
theorem finite_bounds : FiniteBounds := by
  refine ⟨cutoff 8 12 29 10 ?_ ?_ ?_ ?_ ?_, cutoff 16 30 367 100 ?_ ?_ ?_ ?_ ?_,
    cutoff 32 69 45 10 ?_ ?_ ?_ ?_ ?_, cutoff 64 159 5596 1000 ?_ ?_ ?_ ?_ ?_,
    cutoff 128 358 695 100 ?_ ?_ ?_ ?_ ?_, cutoff 256 797 866 100 ?_ ?_ ?_ ?_ ?_,
    cutoff 512 1759 1082 100 ?_ ?_ ?_ ?_ ?_, cutoff 1024 3850 13546 1000 ?_ ?_ ?_ ?_ ?_⟩
  all_goals decide

end Recovery
#oma_guard proof Recovery.finite_bounds Recovery.FiniteBounds
#print axioms Recovery.finite_bounds
