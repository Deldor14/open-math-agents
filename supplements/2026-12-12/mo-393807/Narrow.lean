import Sharp
import Cube
open Finset Real
namespace Recovery

variable {n k : ℕ}

lemma size_bound (S : Fin n → Finset (Fin k))
    (dis : ∀ j l, j ≠ l → Disjoint (S j) (S l)) {t : ℝ}
    (ht : 0 < t) (scale : (k : ℝ) * log 2 = n * log t) :
    (n : ℝ) ≤ (∑ j, mass (S j)) * t := by
  have B : ∀ j, 1 + log t - ((S j).card : ℝ) * log 2 ≤ mass (S j) * t := by
    intro j
    have H := log_le_sub_one_of_pos (mul_pos (mass_pos (S j)) ht)
    rw [log_mul (mass_pos _).ne' ht.ne',mass,log_inv,log_pow] at H
    unfold mass
    linarith
  have top : ∑ j, (S j).card ≤ k := by
    rw [← card_biUnion (show (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint S from
      fun j _ l _ ne => dis j l ne)]
    simpa using card_le_univ (univ.biUnion S)
  have c : ∑ j, ((S j).card : ℝ) ≤ k := by exact_mod_cast top
  have H := sum_le_sum (s := univ) fun j _ => B j
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul,← sum_mul] at H
  linarith [mul_le_mul_of_nonneg_right c (log_nonneg (by norm_num : (1:ℝ) ≤ 2))]

lemma narrow {Ω : Type} [Fintype Ω] [Nonempty Ω]
    {p : Fin n → ℝ} {L R : Fin n → Ω → ℝ} (l : Trials L p) (r : Trials R p)
    {u v : Ω → ℝ} (en : ∑ x, ((3*u x-1)^2+(3*v x-2)^2) ≤ (Fintype.card Ω : ℝ)*2)
    (shift : ∑ x, total L x * v x ≤ ∑ x, total R x * u x)
    {t : ℝ} (ht : 0 < t) (hn : 0 < (n : ℝ))
    (size : (n : ℝ) ≤ (∑ j, p j)*t) (fail : 4*t^2*(t-1) < 9*n) :
    t * ∑ x, (v x - u x) < (Fintype.card Ω : ℝ) := by
  let μ := ∑ j, p j
  have hμ : 0 < μ := pos_of_mul_pos_left (hn.trans_le size) ht.le
  let b := 3*μ/(2*t)
  have hb : 0 < b := by unfold b; positivity
  have eq : μ = 2*b*t/3 := by unfold b; field_simp
  have gap : μ - (∑ j, p j^2) < b^2 := sharp_gap ht hn size fail (lower_squares hn p)
  have N : 0 < (Fintype.card Ω : ℝ) := by exact_mod_cast Fintype.card_pos
  have step : 3*b*μ*(∑ x, (v x-u x)) <
      (Fintype.card Ω : ℝ) * (b^2+b^2) :=
    (sharp_shift l r en shift hb).trans_lt
      (mul_lt_mul_of_pos_left (add_lt_add_left gap _) N)
  rw [eq] at step
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*b^2 by positivity)
  linarith
end Recovery
