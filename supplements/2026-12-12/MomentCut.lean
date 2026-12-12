import MomentContinuous

namespace SafeMoments
open SafeDensity Real Filter Topology MeasureTheory Finset
variable {f : ℕ → ℝ} {a : ℝ}

theorem cut_sm (pos : ∀ n, 0 ≤ f n) (h : Residue f a) {r u : ℝ} (rp : 0 < r)
    (up : 0 < u) : Summable (fun n => cut r (point u n) * wt f u n) := by
  apply Summable.of_nonneg_of_le _ _ ((wt_sum h up).mul_left (1/r))
  · intro n
    apply mul_nonneg _ (wt_nonneg pos up n)
    unfold cut
    split
    next hx => exact div_nonneg zero_le_one (rp.le.trans hx)
    exact le_rfl
  intro n
  apply mul_le_mul_of_nonneg_right _ (wt_nonneg pos up _)
  unfold cut
  split
  next hx => exact one_div_le_one_div_of_le rp hx
  positivity

theorem cut_limit (pos : ∀ n, 0 ≤ f n) (h : Residue f a) (ap : 0 ≤ a)
    {r : ℝ} (rp : 0 < r) (r1 : r < 1) :
    Tendsto (test f (cut r)) (𝓝[>] (0:ℝ)) (𝓝 (a * Real.log (1/r))) := by
  have co : ContinuousAt (fun x : ℝ => a * Real.log (1/x)) r := by
    fun_prop (disch := positivity)
  apply tendsto_order.mpr
  constructor
  · intro y hy
    have le : ∀ᶠ c : ℝ in 𝓝[>] r, y < a * Real.log (1/c) :=
      co.continuousWithinAt.tendsto.eventually (lt_mem_nhds hy)
    have lt : ∀ᶠ c : ℝ in 𝓝[>] r, c < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds r1)
    obtain ⟨c,gt,hc,cy⟩ := (Filter.Eventually.and (show ∀ᶠ c : ℝ in 𝓝[>] r, r < c from self_mem_nhdsWithin) (lt.and le)).exists
    have rc : r < c := gt
    have lim := continuous_test pos h ap (ramp_continuous rp rc)
    have big := cy.trans_le (mul_le_mul_of_nonneg_left (ramp_integral_lower rp rc hc) ap)
    filter_upwards [self_mem_nhdsWithin,lim.lim.eventually (lt_mem_nhds big)] with u hu hi
    have up : 0 < u := hu
    exact lt_of_lt_of_le hi (compare pos (fun x _ => ramp_upper rp rc x) up
      (lim.sm up) (cut_sm pos h rp up))
  intro y hy
  have le : ∀ᶠ b : ℝ in 𝓝[<] r, a * Real.log (1/b) < y :=
    co.continuousWithinAt.tendsto.eventually (gt_mem_nhds hy)
  have lt : ∀ᶠ b : ℝ in 𝓝[<] r, 0 < b := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds rp)
  obtain ⟨b,lt,bp,by'⟩ := (Filter.Eventually.and (show ∀ᶠ b : ℝ in 𝓝[<] r, b < r from self_mem_nhdsWithin) (lt.and le)).exists
  have br : b < r := lt
  have lim := continuous_test pos h ap (ramp_continuous bp br)
  have small := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ramp_integral_upper bp br r1) ap) by'
  filter_upwards [self_mem_nhdsWithin,lim.lim.eventually (gt_mem_nhds small)] with u hu hi
  have up : 0 < u := hu
  exact lt_of_le_of_lt (compare pos (fun x _ => ramp_lower bp br x) up
    (cut_sm pos h rp up) (lim.sm up)) hi

end SafeMoments
#print axioms SafeMoments.cut_limit

namespace SafeMoments
open SafeDensity Real Filter Topology MeasureTheory Finset
variable {f : ℕ → ℝ} {a : ℝ}

theorem point_iff {n T : ℕ} (np : 0 < n) (tp : 1 < T) (b : ℝ) :
    Real.exp (-b) ≤ point ((Real.log T)⁻¹) n ↔ (Nat.cast n:ℝ) ≤ (T:ℝ)^b := by
  have n0 : 0 < (Nat.cast n:ℝ) := by exact_mod_cast np
  have t1 : 1 < (T:ℝ) := by exact_mod_cast tp
  have t0 : 0 < (T:ℝ) := by linarith
  have tl := Real.log_pos t1
  unfold point
  rw [Real.rpow_def_of_pos n0,Real.exp_le_exp,Real.rpow_def_of_pos t0,
    ← Real.log_le_iff_le_exp n0,mul_neg,neg_le_neg_iff,← div_eq_mul_inv,div_le_iff₀ tl,mul_comm b]

theorem test_cut_eq (f : ℕ → ℝ) {T : ℕ} (tp : 1 < T) {b : ℝ} (_bp : 0 < b) (b1 : b ≤ 1) :
    test f (cut (Real.exp (-b))) ((Real.log T)⁻¹) =
      (∑ n ∈ Icc 1 T with (Nat.cast n:ℝ) ≤ (T:ℝ)^b, f n / (Nat.cast n:ℝ))/Real.log T := by
  let u := (Real.log T)⁻¹
  have t1 : 1 < (T:ℝ) := by exact_mod_cast tp
  have up : 0 < u := inv_pos.mpr (Real.log_pos t1)
  have bound : (T:ℝ)^b ≤ (T:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le t1.le b1
  unfold test
  rw [tsum_eq_sum (s:=(Icc 1 T).filter (fun n => (Nat.cast n:ℝ) ≤ (T:ℝ)^b)),sum_div]
  · apply sum_congr rfl
    intro n hn
    obtain ⟨le,small⟩ := mem_filter.mp hn
    have np : 0 < n := (mem_Icc.mp le).1
    have n0 : 0 < (Nat.cast n:ℝ) := by exact_mod_cast np
    rw [cut,if_pos ((point_iff np tp b).mpr small)]
    unfold point wt
    rw [Real.rpow_neg n0.le,Real.rpow_add n0,Real.rpow_one]
    field_simp
  intro n hn
  rcases n.eq_zero_or_pos with rfl|np
  · have ne : 1+(Real.log T)⁻¹ ≠ 0 := by change 1+u ≠ 0; positivity
    simp [wt,Real.zero_rpow ne]
  have no : ¬ (Nat.cast n:ℝ) ≤ (T:ℝ)^b := by
    intro small
    exact hn (mem_filter.mpr ⟨mem_Icc.mpr ⟨np,by exact_mod_cast small.trans bound⟩,small⟩)
  rw [cut,if_neg (mt (point_iff np tp b).mp no),zero_mul]

theorem power_limit (pos : ∀ n, 0 ≤ f n) (h : Residue f a) (ap : 0 ≤ a)
    {b : ℝ} (bp : 0 < b) (b1 : b ≤ 1) :
    Tendsto (fun T : ℕ => (∑ n ∈ Icc 1 T with (Nat.cast n:ℝ) ≤ (T:ℝ)^b, f n/(Nat.cast n:ℝ))/Real.log T)
      atTop (𝓝 (a*b)) := by
  have t : Tendsto (fun T : ℕ => (Real.log T)⁻¹) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have lim := (cut_limit pos h ap (Real.exp_pos (-b))
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr bp))).comp t
  rw [Real.exp_neg,one_div,inv_inv,Real.log_exp] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 1] with T ht
  simpa only [Real.exp_neg,Function.comp_apply] using test_cut_eq f ht bp b1

end SafeMoments
#print axioms SafeMoments.power_limit
