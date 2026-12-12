import Moments
open Finset Real
namespace Recovery

variable {Ω : Type} [Fintype Ω] {n : ℕ} {p : Fin n → ℝ} {A : Fin n → Ω → ℝ}

lemma centered (h : Trials A p) (b a : ℝ) (u : Ω → ℝ) :
    6*b*((∑ x, total A x * u x) - (∑ j, p j) * ∑ x, u x) ≤
    (Fintype.card Ω : ℝ) * ((∑ j, p j) - (∑ j, p j ^ 2)) +
    b^2 * ∑ x, (3*u x-a)^2 := by
  have P (d v : ℝ) : 6*b*(d*v) - (2*b*a)*d ≤ d^2 + b^2*(3*v-a)^2 := by
    linarith [sq_nonneg (d-b*(3*v-a))]
  have H := sum_le_sum (s := univ) (fun x _ => P (total A x - ∑ j,p j) (u x))
  rw [sum_add_distrib, h.variance, ← mul_sum, sum_sub_distrib, ← mul_sum, ← mul_sum] at H
  simp only [sub_mul, sum_sub_distrib, ← mul_sum, h.sum_total, sum_const,
    card_univ,nsmul_eq_mul] at H
  linarith

lemma sharp_shift {L R : Fin n → Ω → ℝ} (l : Trials L p) (r : Trials R p)
    {u v : Ω → ℝ} (en : ∑ x, ((3*u x-1)^2+(3*v x-2)^2) ≤ (Fintype.card Ω : ℝ)*2)
    (shift : ∑ x, total L x * v x ≤ ∑ x, total R x * u x) {b : ℝ} (hb : 0 < b) :
    3*b*(∑ j, p j)*(∑ x, (v x - u x)) ≤
      (Fintype.card Ω : ℝ) * ((∑ j, p j) - (∑ j, p j ^ 2) + b^2) := by
  have rev := centered l (-b) 2 v
  have fw := centered r b 1 u
  rw [sum_sub_distrib]
  rw [sum_add_distrib] at en
  linarith [mul_le_mul_of_nonneg_left shift hb.le, mul_le_mul_of_nonneg_left en (sq_nonneg b)]

lemma sharp_gap {t μ N s : ℝ} (ht : 0 < t) (hn : 0 < N)
    (size : N ≤ μ*t) (fail : 4*t^2*(t-1) < 9*N) (sq : μ^2 / N ≤ s) :
    μ - s < (3*μ/(2*t))^2 := by
  have hμ : 0 < μ := pos_of_mul_pos_left (hn.trans_le size) ht.le
  have aux : μ - μ^2 / N ≤ μ^2 / N * (t-1) := by
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left size hμ.le]
  apply lt_of_le_of_lt (by linarith : μ-s ≤ μ^2 / N * (t-1))
  field_simp
  nlinarith
end Recovery
