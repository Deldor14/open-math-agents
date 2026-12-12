import Ranks
open Finset Real
namespace Recovery

variable {Ω : Type} [Fintype Ω] {n : ℕ}

lemma ratio_sum (c : ℕ → ℝ) (pos : ∀ i, 0 < c i)
    (last : 1 ≤ c n) {t : ℝ} (ht : 0 < t) (scale : log (c 0) = n * log t) :
    (n : ℝ) ≤ t * ∑ i : Fin n, c (i.val+1) / c i.val := by
  have B : ∀ i : ℕ, 1 + log t + (log (c (i+1)) - log (c i)) ≤ t * (c (i+1) / c i) := by
    intro i
    have H := log_le_sub_one_of_pos (mul_pos ht (div_pos (pos (i+1)) (pos i)))
    rw [log_mul ht.ne' (div_pos (pos (i+1)) (pos i)).ne',
        log_div (pos (i+1)).ne' (pos i).ne'] at H
    linarith
  have H := sum_le_sum (s := range n) fun i _ => B i
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    sum_range_sub (fun i => log (c i)), ← mul_sum, scale] at H
  rw [Fin.sum_univ_eq_sum_range (fun i => c (i+1) / c i)]
  linarith [log_nonneg last]

lemma telescope (Z : Ω → Fin n → ℝ) {t : ℝ} (ht : 0 < t)
    (scale : log (Fintype.card Ω) = n * log t) (x : Ω) :
    (n : ℝ) ≤ t * ∑ i : Fin n, (rank Z i (· ≤ ·) x - rank Z i (· < ·) x) := by
  simp_rw [jump]
  refine ratio_sum (fun i => (fiber Z i x).card) (fun i => count_pos Z i x) ?_ ht ?_
  · have hp := count_pos Z n x
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast hp : 0 < (fiber Z n x).card)
  · simpa [fiber] using scale
end Recovery
