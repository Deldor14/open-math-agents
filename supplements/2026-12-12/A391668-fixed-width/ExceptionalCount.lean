import WholePeriods
import PrimeScale
import MissingPrime

namespace FixedPrimeBlocks
open Finset Nat Filter Real Topology OMA.S_oeis_a391668
open scoped Classical

/-- Count actual values of the sequence above the prime cut-off. -/
noncomputable def exceptional (N y k : ℕ) := ((range N).filter (fun n => y < T n k)).card

theorem exceptional_eq (N y k : ℕ) : exceptional N y k = hits N y k := by
  simp only [exceptional,hits,covered_iff]

theorem uniform_bounds (k : ℕ) (hk : 0 < k) {e : ℝ} (he : 0 < e) :
    ∀ᶠ y : ℕ in atTop, ∀ N : ℕ,
    (N:ℝ)*exp (-(1+e)*y)-1 ≤ exceptional N y k ∧
    (exceptional N y k:ℝ) ≤ (N:ℝ)*exp (-(1-e)*y) + exp (e*y) := by
  have h₁ := period_scale.eventually (lt_mem_nhds (show (1-e/2:ℝ) < 1 by linarith))
  have h₂ := period_scale.eventually (gt_mem_nhds (show (1:ℝ) < 1+e by linarith))
  filter_upwards [h₁,h₂,patterns_exp k hk (half_pos he),eventually_gt_atTop 0] with y hlo hhi hb hy N
  let P := primorial y
  let R := patterns y k
  have yp : 0 < (y:ℝ) := by exact_mod_cast hy
  have pp : 0 < (P:ℝ) := by exact_mod_cast primorial_pos y
  have rp : 1 ≤ R := Finset.one_le_prod' (fun p hp => le_min hk (mem_primesLE.mp hp).2.pos)
  change 1-e/2 < Real.log (P:ℝ)/y at hlo
  change Real.log (P:ℝ)/y < 1+e at hhi
  have low : exp ((1-e/2)*y) ≤ (P:ℝ) := (Real.le_log_iff_exp_le pp).mp ((lt_div_iff₀ yp).mp hlo).le
  have high : (P:ℝ) ≤ exp ((1+e)*y) := (Real.log_le_iff_le_exp pp).mp ((div_lt_iff₀ yp).mp hhi).le
  change (R:ℝ) ≤ exp (e/2*y) at hb
  have cmp : (R:ℝ)/P ≤ exp (-(1-e)*y) := by
    calc (R:ℝ)/P ≤ exp (e/2*y)/exp ((1-e/2)*y) := by gcongr
         _ = exp (-(1-e)*y) := by rw [← Real.exp_sub]; congr 1; ring
  have floorHi : ((N/P:ℕ):ℝ) ≤ (N:ℝ)/P := by
    apply (le_div_iff₀ pp).mpr
    exact_mod_cast Nat.div_mul_le_self N P
  have floorLo : (N:ℝ)/P ≤ ((N/P:ℕ):ℝ)+1 := by
    apply (div_le_iff₀ pp).mpr
    exact_mod_cast (show N ≤ (N/P+1)*P by simpa [Nat.mul_comm] using (Nat.lt_mul_div_succ N (primorial_pos y)).le)
  rw [exceptional_eq]
  constructor
  · have one : N/P ≤ N/P*R := Nat.le_mul_of_pos_right _ rp
    have le : ((N/P:ℕ):ℝ) ≤ hits N y k := by exact_mod_cast one.trans (hits_ge N y k)
    have h : (N:ℝ)*exp (-(1+e)*y) ≤ (N:ℝ)/P := by
      rw [neg_mul,Real.exp_neg,← div_eq_mul_inv]
      gcongr
    linarith
  · have h : (hits N y k:ℝ) ≤ (((N/P:ℕ):ℝ)+1)*R := by exact_mod_cast hits_le N y k
    calc (hits N y k:ℝ) ≤ _ := h
         _ ≤ ((N:ℝ)/P+1)*R := by gcongr
         _ = N*((R:ℝ)/P)+R := by ring
         _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left cmp (Nat.cast_nonneg N))
           (hb.trans (exp_le_exp.mpr (by nlinarith)))

end FixedPrimeBlocks
