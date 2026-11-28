import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-! A probability partition with a small third moment has many cells
of mass at least half the uniform cell mass. -/

namespace Erdos142ThresholdThirdMoment
open Finset

/-- If N cells carry total probability one, the square of the number
of cells of mass at least 1/(2N), times the full third moment, is at
least 1/8. The underlying cells may have any finite index type. -/
theorem mass_bound {ι : Type*} (cells : Finset ι) (p : ι → ℝ)
    (nonneg : ∀ i ∈ cells, 0 ≤ p i) (mass : ∑ i ∈ cells, p i = 1) :
    let U := cells.filter (fun i => 1 / (2 * (cells.card : ℝ)) ≤ p i)
    (1 : ℝ) / 8 ≤ (U.card : ℝ) ^ 2 * ∑ i ∈ cells, (p i) ^ 3 := by
  classical
  let U := cells.filter (fun i => 1 / (2 * (cells.card : ℝ)) ≤ p i)
  change _ ≤ (U.card : ℝ) ^ 2 * _
  have hN : 0 < (cells.card : ℝ) := by
    have h : cells.Nonempty := by
      by_contra! he
      simp [he] at mass
    exact_mod_cast card_pos.mpr h
  have sub : U ⊆ cells := filter_subset _ _
  have count : ((cells \ U).card : ℝ) ≤ cells.card := by
    exact_mod_cast card_le_card (sdiff_subset (t := U))
  have small : ∑ i ∈ cells \ U, p i ≤ 1 / 2 := by
    calc
      _ ≤ ∑ _i ∈ cells \ U, 1 / (2 * (cells.card : ℝ)) := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hc, hu⟩ := mem_sdiff.mp hi
        exact le_of_lt (lt_of_not_ge (fun h => hu (mem_filter.mpr ⟨hc, h⟩)))
      _ = ((cells \ U).card : ℝ) * (1 / (2 * (cells.card : ℝ))) := by simp
      _ ≤ (cells.card : ℝ) * (1 / (2 * (cells.card : ℝ))) :=
        mul_le_mul_of_nonneg_right count (by positivity)
      _ = 1 / 2 := by field_simp
  have full := sum_sdiff sub (f := p)
  rw [mass] at full
  have half : (1 : ℝ) / 2 ≤ ∑ i ∈ U, p i := by linarith only [full, small]
  have cube : (∑ i ∈ U, p i) ^ 3 ≤ (U.card : ℝ)^2 * ∑ i ∈ U, (p i)^3 :=
    pow_sum_le_card_mul_sum_pow (fun i hi => nonneg i (sub hi)) 2
  have extend : ∑ i ∈ U, (p i)^3 ≤ ∑ i ∈ cells, (p i)^3 :=
    sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => pow_nonneg (nonneg i hi) _)
  calc
    (1 : ℝ) / 8 = (1 / 2 : ℝ)^3 := by norm_num
    _ ≤ (∑ i ∈ U, p i)^3 := pow_le_pow_left₀ (by norm_num) half 3
    _ ≤ _ := cube.trans (mul_le_mul_of_nonneg_left extend (sq_nonneg _))

#print axioms mass_bound
end Erdos142ThresholdThirdMoment
