import RothCubicRank

open Finset Erdos142CubicRank
namespace Erdos142FilteredRank

/-- If each retained triple system has rank at most R and every edge participates
in at most c masks, then the full sharp penalty can be multiplied by c / #P. -/
theorem averaged_rank {α β : Type*} [DecidableEq α] [DecidableEq β]
    (V : Finset α) (E : Finset (Finset α)) (P : Finset β) (hp : P.Nonempty)
    (F : β → Finset (Finset α)) (sub : ∀ p ∈ P, F p ⊆ E) (h₃ : ∀ e ∈ E, e.card=3)
    (R c : ℕ) (rank : ∀ p ∈ P, ∀ S ⊆ V, (∀ e ∈ F p, ¬e ⊆ S) → S.card ≤ R)
    (cover : ∀ e ∈ E, (P.filter (fun p => e ∈ F p)).card ≤ c)
    (w : α → ℝ) (hw : ∀ i, 0≤w i) :
    (∑ i ∈ V, w i)^3 ≤ (R:ℝ)^2 * ((∑ i ∈ V, w i^3)+
      (15/4)*((c:ℝ)/(P.card:ℝ))*∑ e ∈ E, ∏ i ∈ e, w i) := by
  classical
  let v := fun e : Finset α => ∏ i ∈ e, w i
  have incl (p : β) (mem : p ∈ P) :
      (∑ e ∈ F p, v e) = ∑ e ∈ E, if e ∈ F p then v e else 0 := by
    rw [sum_ite_mem, inter_eq_right.mpr (sub p mem)]
  have maskCount :
      (∑ p ∈ P, ∑ e ∈ F p, v e) ≤ (c:ℝ)*∑ e ∈ E, v e := by
    calc
      _ = ∑ p ∈ P, ∑ e ∈ E, if e ∈ F p then v e else 0 := sum_congr rfl incl
      _ = ∑ e ∈ E, ∑ p ∈ P, if e ∈ F p then v e else 0 := sum_comm
      _ ≤ _ := by
        rw [mul_sum]
        apply sum_le_sum
        intro e he
        simp only [←sum_filter, sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast cover e he)
          (prod_nonneg (fun i _ => hw i))
  have each (p : β) (mem : p ∈ P) := rank_inequality V (F p)
    (fun e he => h₃ e (sub p mem he)) R (rank p mem) w hw
  have total := sum_le_sum each
  simp only [cost,mul_add, sum_add_distrib, sum_const, nsmul_eq_mul] at total
  have equalPart : (∑ p ∈ P, (R:ℝ)^2 * (15/4 * ∑ e ∈ F p, ∏ i ∈ e, w i)) =
      (R:ℝ)^2*(15/4)*(∑ p ∈ P, ∑ e ∈ F p, v e) := by
    simp only [v, mul_assoc, mul_sum]
  rw [equalPart] at total
  have b := mul_le_mul_of_nonneg_left maskCount (show 0 ≤ (R:ℝ)^2*(15/4) by positivity)
  have pp : (0:ℝ)<P.card := by exact_mod_cast card_pos.mpr hp
  change _ ≤ (R:ℝ)^2*((∑ i ∈ V, w i^3)+(15/4)*((c:ℝ)/(P.card:ℝ))*(∑ e ∈ E, v e))
  apply (le_of_mul_le_mul_left ?_ pp : _)
  field_simp
  linarith

/-- Subtraction of the filtered lower bound controls the unfiltered edge cost. -/
theorem excess {J T cutoff penalty K scale eps : ℝ}
    (filtered : K ≤ J+cutoff*T) (near : J+penalty*T ≤ scale+eps) :
    (penalty-cutoff)*T ≤ scale+eps-K := by linarith

/-- After inserting the two levels from interval_equality at an exact minimizer,
the arithmetic excess bounds the proportion of full triples. -/
theorem matching_fraction {fraction q aInv : ℝ} (hq : q<1)
    (excess : (1-q)*(10/9)*fraction ≤ 1-aInv) :
    fraction ≤ 9*(1-aInv)/(10*(1-q)) := by
  apply (le_div_iff₀ (by linarith : 0<10*(1-q))).mpr
  linarith

end Erdos142FilteredRank

#print axioms Erdos142FilteredRank.averaged_rank
#print axioms Erdos142FilteredRank.excess
#print axioms Erdos142FilteredRank.matching_fraction
