import GapFibers
import DivisorMean

namespace A337121Upper
open Real Filter Finset Topology

theorem pointwise_cap :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ p : ℕ in atTop,
      ((pairs p).card:ℝ)*Real.log p ≤ C*p*Real.log (Real.log p) := by
  let B := Real.log 4 + 1
  let K := 2/Real.log 2 + 2
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have bp : 0 < B := by unfold B; positivity
  have kp : 0 < K := by unfold K; positivity
  refine ⟨K*B+2,by positivity,?_⟩
  have slow : Tendsto (fun p : ℕ => Real.log (Real.log p)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have faster := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have pi := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ)<1 by norm_num))
  filter_upwards [slow.eventually (eventually_ge_atTop 1),faster.eventually (eventually_ge_atTop 1),pi]
    with p s l pi
  let L := Real.log p
  let u := Real.log L
  change 1 ≤ u at s
  change 1 ≤ L at l
  have lp : 0<L := by linarith
  have pi' : (p.primeCounting:ℝ)*L ≤ B*p := by
    apply (le_div_iff₀ lp).mp
    simpa [B,L] using pi
  let r := ⌈2*u/Real.log 2⌉₊
  have low : 2*u ≤ (r:ℝ)*Real.log 2 :=
    (div_le_iff₀ two).mp (Nat.le_ceil _)
  have high : (r:ℝ)+1 ≤ K*u := by
    have c := (Nat.ceil_lt_add_one (a:=2*u/Real.log 2) (by positivity)).le
    change (r:ℝ) ≤ _ at c
    unfold K
    rw [add_mul,div_mul_eq_mul_div]
    linarith
  have power : L^2 ≤ (2:ℝ)^r := by
    have e := Real.exp_le_exp.mpr low
    rw [two_mul,Real.exp_add,Real.exp_log lp,←Real.log_pow,Real.exp_log (by positivity)] at e
    simpa [pow_two] using e
  have cap := finite_cap p r
  have c : (2:ℝ)^r*((pairs p).card:ℝ) ≤ (2:ℝ)^r*((r:ℝ)+1)*p.primeCounting +
        (∑ n ∈ Icc 1 p, n.divisors.card : ℕ) := by exact_mod_cast cap
  have c' : (2:ℝ)^r*((pairs p).card:ℝ) ≤ (2:ℝ)^r*((r:ℝ)+1)*p.primeCounting + (p:ℝ)*(1+L) :=
    c.trans (add_le_add_right (divisor_mean p) _)
  have po : 0 < (2:ℝ)^r := by positivity
  have bd : ((pairs p).card:ℝ) ≤ ((r:ℝ)+1)*p.primeCounting + (p:ℝ)*(1+L)/(2:ℝ)^r := by
    apply (mul_le_mul_iff_right₀ po).mp
    rw [mul_add,←mul_div_assoc, mul_div_cancel_left₀ _ po.ne']
    linarith only [c']
  have main := (mul_le_mul_of_nonneg_left pi' (by positivity : 0 ≤ (r:ℝ)+1)).trans
    (mul_le_mul_of_nonneg_right high (mul_nonneg bp.le (Nat.cast_nonneg p)))
  have err : ((p:ℝ)*(1+L)/(2:ℝ)^r)*L ≤ 2*p := by
    rw [div_mul_eq_mul_div,div_le_iff₀ po]
    have lower : (1+L)*L ≤ 2*(2:ℝ)^r := by nlinarith only [power,mul_nonneg lp.le (sub_nonneg.mpr l)]
    linarith only [mul_le_mul_of_nonneg_left lower (Nat.cast_nonneg p)]
  change ((pairs p).card:ℝ)*L ≤ (K*B+2)*p*u
  linarith only [mul_le_mul_of_nonneg_right bd lp.le,main,err,
    mul_le_mul_of_nonneg_left s (show 0 ≤ 2*(p:ℝ) by positivity)]

theorem sublinear : Tendsto (fun p : ℕ => ((pairs p).card:ℝ)/p) atTop (𝓝 0) := by
  obtain ⟨C,cp,h⟩ := pointwise_cap
  have ratio := ((isLittleO_log_rpow_atTop (r:=(1:ℝ)) zero_lt_one).tendsto_div_nhds_zero).comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  simp only [Real.rpow_one,Function.comp_def] at ratio
  have up := ratio.const_mul C
  rw [mul_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds up
  · exact Eventually.of_forall fun _ => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  filter_upwards [h,eventually_gt_atTop 1] with p b hp
  have pos : 0 < (p:ℝ) := by exact_mod_cast (show 0 < p by omega)
  have logpos : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp)
  rw [← mul_div_assoc,div_le_div_iff₀ pos logpos]
  linarith only [b]

end A337121Upper
#print axioms A337121Upper.pointwise_cap
#print axioms A337121Upper.sublinear
