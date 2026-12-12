import PrimeNumberTheoremAnd.Wiener
import BlockCount

namespace FixedPrimeBlocks
open Finset Nat Filter Real Topology ArithmeticFunction
open scoped BigOperators

private theorem psi_eq_sum (y : ℕ) : Chebyshev.psi y = cumsum vonMangoldt (y+1) := by
  simp only [Chebyshev.psi,Nat.floor_natCast,cumsum]
  rw [range_succ_eq_Icc_zero,Finset.Icc_eq_cons_Ioc (Nat.zero_le y), Finset.sum_cons]
  simp

/-- The logarithm of one wheel period is asymptotic to the cut-off, by the PNT. -/
theorem period_scale :
    Tendsto (fun y : ℕ => Real.log (primorial y)/y) atTop (𝓝 1) := by
  have shift : Tendsto (fun y : ℕ => ((y:ℝ)+1)/y) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ)) (f := (atTop : Filter ℕ))).add
      (tendsto_const_div_atTop_nhds_zero_nat (1:ℝ))
    rw [add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with y hy
    field_simp
  have ps : Tendsto (fun y : ℕ => Chebyshev.psi y/y) atTop (𝓝 1) := by
    have h := (WeakPNT.comp (tendsto_add_atTop_nat 1)).mul shift
    rw [one_mul] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop 0] with y hy
    simp only [Function.comp_apply,psi_eq_sum,Nat.cast_add,Nat.cast_one]
    field_simp
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have tend : Tendsto (fun y : ℕ => C / Real.sqrt y) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have diff : Tendsto (fun y : ℕ => (Chebyshev.psi y-Chebyshev.theta y)/y) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall fun y => div_nonneg
      (sub_nonneg.mpr (Chebyshev.theta_le_psi _)) (Nat.cast_nonneg _)) _ tend
    filter_upwards [eventually_gt_atTop 0] with y hy
    have yr : 0 < (y:ℝ) := by exact_mod_cast hy
    have sq := Real.mul_self_sqrt yr.le
    have ht := hC y
    apply (div_le_div_iff₀ yr (Real.sqrt_pos.mpr yr)).mpr
    calc (Chebyshev.psi y - Chebyshev.theta y) * Real.sqrt y
         ≤ C * Real.sqrt y * Real.sqrt y := by gcongr
       _ = C * y := by rw [mul_assoc,sq]
  have h := ps.sub diff
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with y
  rw [← sub_div,show Chebyshev.psi y - (Chebyshev.psi y - Chebyshev.theta y) = Chebyshev.theta y by ring,
    Chebyshev.theta_eq_log_primorial,Nat.floor_natCast]

theorem patterns_le (k y : ℕ) : patterns y k ≤ k^(primesLE y).card := by
  unfold patterns
  rw [←Finset.prod_const]
  exact Finset.prod_le_prod' fun p _ => min_le_left k p

theorem patterns_exp (k : ℕ) (hk : 0 < k) {e : ℝ} (he : 0 < e) :
    ∀ᶠ y : ℕ in atTop, (patterns y k : ℝ) ≤ exp (e*y) := by
  have hpi := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (Chebyshev.eventually_primeCounting_le (ε := 1) zero_lt_one)
  have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop
    ((Real.log 4+1)*Real.log k/e+1)
  filter_upwards [hpi,hl,eventually_gt_atTop 1] with y py ly hy
  change ((Nat.primeCounting ⌊(y : ℝ)⌋₊):ℝ) ≤ (Real.log 4+1)*y/Real.log y at py
  rw [Nat.floor_natCast] at py
  have yp : 0 < Real.log y := log_pos (by exact_mod_cast hy)
  have kp : 0 ≤ Real.log k := log_nonneg (by exact_mod_cast hk)
  change _ ≤ Real.log y at ly
  have hb : (Real.log 4+1)*Real.log k ≤ e*Real.log y := by
    have h : (Real.log 4+1)*Real.log k/e ≤ Real.log y := by linarith
    linarith [(div_le_iff₀ he).mp h]
  have pl : ((primesLE y).card:ℝ)*Real.log k ≤ e*y := by
    rw [primesLE_card_eq_primeCounting]
    calc _ ≤ (Real.log 4+1)*(y:ℝ)/Real.log y * Real.log k := by gcongr
         _ ≤ e*y := by rw [div_mul_eq_mul_div,div_le_iff₀ yp]; nlinarith [mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg y)]
  calc (patterns y k : ℝ) ≤ (k:ℝ)^(primesLE y).card := by exact_mod_cast patterns_le k y
       _ = exp (((primesLE y).card:ℝ)*Real.log k) := by rw [← Real.log_pow,Real.exp_log (by positivity)]
       _ ≤ _ := exp_le_exp.mpr pl
end FixedPrimeBlocks
