import Mathlib

/-! Finite second-moment estimate for hitting an arithmetic progression in
one randomly chosen row. The weights may describe any finite probability space. -/

namespace Erdos142AffineRows
open Finset

/-- Equal inclusion probabilities give the mean for a finite set of visits. -/
theorem visit_mean {Ω ι : Type*} (S : Finset Ω) (visits : Finset ι) (w : Ω → ℝ)
    (Y : ι → Ω → ℝ) (ρ : ℝ) (marginal : ∀ i, ∑ ω ∈ S, w ω*Y i ω = ρ) :
    ∑ ω ∈ S, w ω*(∑ i ∈ visits, Y i ω) = (visits.card:ℝ)*ρ := by
  simp_rw [mul_sum]
  rw [sum_comm]
  simp [marginal]

/-- A one-visit second moment at most ρ and pairwise inclusion probability
at most ρ² give the required second moment for the total number of hits. -/
theorem visit_moment {Ω ι : Type*} (S : Finset Ω) (visits : Finset ι) (w : Ω → ℝ)
    (Y : ι → Ω → ℝ) (ρ : ℝ) (diag : ∀ i, ∑ ω ∈ S, w ω*(Y i ω)^2 ≤ ρ)
    (off : ∀ i j, i ≠ j → ∑ ω ∈ S, w ω*Y i ω*Y j ω ≤ ρ^2) :
    ∑ ω ∈ S, w ω*(∑ i ∈ visits, Y i ω)^2 ≤
      ((visits.card:ℝ)*ρ)*(1+(visits.card:ℝ)*ρ) := by
  classical
  induction visits using Finset.induction_on with
  | empty => simp
  | @insert i v hi ih =>
    have cross : ∑ ω ∈ S, w ω*Y i ω*(∑ j ∈ v, Y j ω) ≤ (v.card:ℝ)*ρ^2 := by
      simp_rw [mul_sum]
      rw [sum_comm]
      calc
        _ ≤ ∑ _j ∈ v, ρ^2 := sum_le_sum fun j hj => off i j (by rintro rfl; exact hi hj)
        _ = _ := by simp
    have expansion : ∑ ω ∈ S, w ω*(∑ j ∈ insert i v, Y j ω)^2 =
        (∑ ω ∈ S, w ω*(∑ j ∈ v, Y j ω)^2) +
        2*(∑ ω ∈ S, w ω*Y i ω*(∑ j ∈ v, Y j ω)) + ∑ ω ∈ S, w ω*(Y i ω)^2 := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro ω _
      rw [sum_insert hi]
      ring
    rw [expansion,card_insert_of_notMem hi,Nat.cast_add_one]
    nlinarith only [ih,cross,diag i,sq_nonneg ρ]

/-- If the expected hit count is μ and its variance is at most μ, the
probability of missing is at most 1/(1+μ). The second moment hypothesis is
the equivalent uncentered bound for normalized weights. -/
theorem miss_bound {Ω : Type*} (S : Finset Ω) (w X : Ω → ℝ) (μ : ℝ)
    (hw : ∀ ω ∈ S, 0 ≤ w ω) (total : ∑ ω ∈ S, w ω = 1)
    (mean : ∑ ω ∈ S, w ω*X ω = μ)
    (moment : ∑ ω ∈ S, w ω*(X ω)^2 ≤ μ*(1+μ)) (hμ : 0 ≤ μ) :
    ∑ ω ∈ S, (if X ω=0 then w ω else 0) ≤ 1/(1+μ) := by
  classical
  let F := ∑ ω ∈ S, (if X ω=0 then w ω else 0)
  change F ≤ 1/(1+μ)
  have pos : 0 < 1+μ := by linarith
  have point (ω : Ω) (hω : ω ∈ S) :
      (1+μ)^2 * (if X ω=0 then w ω else 0) ≤
        w ω*(X ω)^2 - (2*(1+μ))*(w ω*X ω) + (1+μ)^2*w ω := by
    by_cases hx : X ω=0
    · simp [hx]
    · simp only [if_neg hx,mul_zero]
      nlinarith only [mul_nonneg (hw ω hω) (sq_nonneg (X ω-(1+μ)))]
  have h := sum_le_sum point
  rw [← mul_sum, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, mean,total] at h
  change (1+μ)^2*F ≤ _ at h
  apply (le_div_iff₀ pos).2
  by_contra! bad
  have hm := mul_lt_mul_of_pos_right bad pos
  nlinarith only [h,moment,hm]

/-- The previous estimate with the choice μ ≥ 1. -/
theorem miss_half {Ω : Type*} (S : Finset Ω) (w X : Ω → ℝ) {μ : ℝ}
    (hw : ∀ ω ∈ S, 0 ≤ w ω) (total : ∑ ω ∈ S, w ω = 1)
    (mean : ∑ ω ∈ S, w ω*X ω = μ)
    (moment : ∑ ω ∈ S, w ω*(X ω)^2 ≤ μ*(1+μ)) (hμ : 1 ≤ μ) :
    ∑ ω ∈ S, (if X ω=0 then w ω else 0) ≤ 1/2 := by
  refine (miss_bound S w X μ hw total mean moment (by linarith)).trans ?_
  exact one_div_le_one_div_of_le (by norm_num) (by linarith)

/-- A product of independent row miss probabilities is at most 2^(-s). -/
theorem independent_misses {ι : Type*} (rows : Finset ι) (miss : ι → ℝ)
    (lo : ∀ i ∈ rows, 0 ≤ miss i) (hi : ∀ i ∈ rows, miss i ≤ 1/2) :
    ∏ i ∈ rows, miss i ≤ (1/2:ℝ)^rows.card := by
  calc
    _ ≤ ∏ _i ∈ rows, (1/2:ℝ) := prod_le_prod lo hi
    _ = _ := by simp

#print axioms visit_mean
#print axioms visit_moment
#print axioms miss_bound
#print axioms miss_half
#print axioms independent_misses

end Erdos142AffineRows
