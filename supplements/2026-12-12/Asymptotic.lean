import WindowTheory

namespace SafeAsymptotic
open SafeWindows SafeCapacity Filter Real

/-- A uniform first-order lower bound with an explicit linear error term. -/
theorem eventual_bound {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ t : ℕ in atTop, ∀ K : ℕ, Window t K →
      (t : ℝ) * (Real.log t - Real.log 4 - ε) ≤ (K : ℝ) := by
  have limit := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le pos)
  filter_upwards [limit,eventually_ge_atTop 2] with t upper large
  rw [Nat.floor_natCast] at upper
  have size : t.primeCounting ≤ t := by
    rw [← Nat.primesLE_card_eq_primeCounting,Nat.primesLE_eq_filter_Icc_one]
    simpa using Finset.card_filter_le (Finset.Icc 1 t) Nat.Prime
  have lp : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have top := (le_div_iff₀ lp).mp upper
  intro K win
  have lower := logarithmic win t (t-t.primeCounting) (by omega)
  rw [Nat.cast_sub size] at lower
  have step : Real.log t ≤ Real.log (t+1 : ℕ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show t ≤ t+1 by omega))
  have nonneg : 0 ≤ (t:ℝ)-t.primeCounting+1 := by
    have le : (t.primeCounting:ℝ) ≤ t := by exact_mod_cast size
    linarith
  have useful := (mul_le_mul_of_nonneg_right step nonneg).trans lower
  nlinarith only [top,useful,lp]

/-- For every fixed c, no linear window c*t can suffice for all large t. -/
theorem beyond_linear (c : ℝ) :
    ∀ᶠ t : ℕ in atTop, ∀ K : ℕ, Window t K → c*(t:ℝ) < (K:ℝ) := by
  have lim : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventual_bound (show (0:ℝ)<1 by norm_num),
    lim.eventually (eventually_gt_atTop (c+Real.log 4+1)),eventually_ge_atTop 1]
    with t bound huge pos
  intro K win
  apply lt_of_lt_of_le _ (bound K win)
  rw [mul_comm c]
  apply mul_lt_mul_of_pos_left _ (by exact_mod_cast (show 0<t by omega))
  linarith

end SafeAsymptotic
#print axioms SafeAsymptotic.eventual_bound
#print axioms SafeAsymptotic.beyond_linear
