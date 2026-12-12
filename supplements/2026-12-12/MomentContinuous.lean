import MomentPolynomial

namespace SafeMoments
open SafeDensity Real Filter Topology Polynomial MeasureTheory
variable {f : ℕ → ℝ} {a : ℝ}

theorem continuous_sm (pos : ∀ n, 0 ≤ f n) (h : Residue f a) {P : ℝ → ℝ}
    (cp : Continuous P) {u : ℝ} (up : 0 < u) :
    Summable (fun n => P (point u n) * wt f u n) := by
  obtain ⟨b,hb⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=1)).bddAbove_image cp.norm.continuousOn
  apply Summable.of_norm_bounded ((wt_sum h up).mul_left b)
  intro n
  rw [norm_mul,Real.norm_of_nonneg (wt_nonneg pos up _)]
  exact mul_le_mul_of_nonneg_right (hb (Set.mem_image_of_mem _ (point_mem up n)))
    (wt_nonneg pos up _)

theorem compare (pos : ∀ n, 0 ≤ f n) {P Q : ℝ → ℝ}
    (le : ∀ x ∈ Set.Icc (0:ℝ) 1, P x ≤ Q x) {u : ℝ} (up : 0 < u)
    (sp : Summable (fun n => P (point u n) * wt f u n))
    (sq : Summable (fun n => Q (point u n) * wt f u n)) :
    test f P u ≤ test f Q u :=
  sp.tsum_le_tsum (fun n => mul_le_mul_of_nonneg_right (le _ (point_mem up n))
    (wt_nonneg pos up n)) sq

theorem continuous_test (pos : ∀ n, 0 ≤ f n) (h : Residue f a) (ap : 0 ≤ a)
    {P : ℝ → ℝ} (cp : Continuous P) : TestLimit f a P := by
  refine ⟨fun hp => continuous_sm pos h cp hp,?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  let δ := ε / (4*(a+1))
  have dp : 0 < δ := by unfold δ;positivity
  have small : 2*δ*a < ε/2 := by
    have e : δ * (4*(a+1)) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨Q,near⟩ := exists_polynomial_near_of_continuousOn 0 1 P cp.continuousOn δ dp
  let L := Q - C δ
  let U := Q + C δ
  have lo (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      P x - 2*δ ≤ L.eval x ∧ L.eval x ≤ P x := by
    simp only [L,eval_sub,eval_C]
    constructor <;> linarith [(abs_lt.mp (near x hx)).1,(abs_lt.mp (near x hx)).2]
  have hi (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
      P x ≤ U.eval x ∧ U.eval x ≤ P x + 2*δ := by
    simp only [U,eval_add,eval_C]
    constructor <;> linarith [(abs_lt.mp (near x hx)).1,(abs_lt.mp (near x hx)).2]
  have il := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 1 by norm_num)
    ((cp.sub (continuous_const (y:=2*δ))).intervalIntegrable 0 1 (μ:=volume))
    (L.continuous.intervalIntegrable _ _) (fun x hx => (lo x hx).1)
  have iu := intervalIntegral.integral_mono_on (show (0:ℝ) ≤ 1 by norm_num)
    (U.continuous.intervalIntegrable 0 1 (μ:=volume))
    ((cp.add (continuous_const (y:=2*δ))).intervalIntegrable _ _) (fun x hx => (hi x hx).2)
  simp only [Pi.sub_apply,Pi.add_apply] at il iu
  rw [intervalIntegral.integral_sub (cp.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,one_smul] at il
  rw [intervalIntegral.integral_add (cp.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,sub_zero,one_smul] at iu
  have l := polynomial h L
  have r := polynomial h U
  filter_upwards [self_mem_nhdsWithin,Metric.tendsto_nhds.mp l.lim (ε/2) (by positivity),
    Metric.tendsto_nhds.mp r.lim (ε/2) (by positivity)] with u hu lh rh
  have up : 0 < u := hu
  have low := compare pos (fun x hx => (lo x hx).2) up (l.sm up) (continuous_sm pos h cp up)
  have high := compare pos (fun x hx => (hi x hx).1) up (continuous_sm pos h cp up) (r.sm up)
  rw [Real.dist_eq,abs_lt] at lh rh ⊢
  constructor
  · linarith only [lh.1,low,mul_le_mul_of_nonneg_left il ap,small]
  linarith only [rh.2,high,mul_le_mul_of_nonneg_left iu ap,small]

end SafeMoments
#print axioms SafeMoments.continuous_test

namespace SafeMoments
open SafeDensity Real Filter Topology MeasureTheory

noncomputable def cut (r x : ℝ) := if r ≤ x then 1 / x else 0
noncomputable def ramp (b c x : ℝ) :=
  max 0 (min 1 ((x-b)/(c-b))) / max b x

variable {b c x : ℝ}

theorem ramp_continuous (bp : 0 < b) (bc : b < c) : Continuous (ramp b c) := by
  unfold ramp
  apply Continuous.div
  · have ne := sub_ne_zero.mpr bc.ne'
    fun_prop
  · fun_prop
  exact fun y => (bp.trans_le (le_max_left _ _)).ne'

theorem ramp_nonneg (bp : 0 < b) (c x : ℝ) : 0 ≤ ramp b c x :=
  div_nonneg (le_max_left _ _) (bp.le.trans (le_max_left _ _))

theorem ramp_zero (bc : b < c) (xb : x ≤ b) : ramp b c x = 0 := by
  unfold ramp
  have n := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr xb) (sub_nonneg.mpr bc.le)
  rw [max_eq_left ((min_le_right _ _).trans n),zero_div]

theorem ramp_one (bc : b < c) (cx : c ≤ x) : ramp b c x = 1 / x := by
  unfold ramp
  have l := (one_le_div (sub_pos.mpr bc)).mpr (by linarith : c - b ≤ x - b)
  rw [min_eq_left l,max_eq_right zero_le_one,max_eq_right (bc.le.trans cx)]

theorem ramp_upper (bp : 0 < b) (bc : b < c) (x : ℝ) : ramp b c x ≤ cut b x := by
  unfold cut
  split
  next bx =>
    unfold ramp
    rw [max_eq_right bx]
    exact div_le_div_of_nonneg_right (max_le zero_le_one (min_le_left _ _)) (bp.le.trans bx)
  next bx => exact (ramp_zero bc (le_of_not_ge bx)).le

theorem ramp_lower (bp : 0 < b) (bc : b < c) (x : ℝ) : cut c x ≤ ramp b c x := by
  unfold cut
  split
  next cx => exact (ramp_one bc cx).symm.le
  exact ramp_nonneg bp _ _

theorem ramp_integral_lower (bp : 0 < b) (bc : b < c) (c1 : c < 1) :
    Real.log (1/c) ≤ ∫ x in (0:ℝ)..1, ramp b c x := by
  have co := ramp_continuous bp bc
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (co.intervalIntegrable 0 c) (co.intervalIntegrable c 1)]
  have cp := bp.trans bc
  apply le_add_of_nonneg_of_le (intervalIntegral.integral_nonneg_of_forall cp.le (ramp_nonneg bp _))
  rw [← integral_one_div_of_pos cp one_pos]
  exact le_of_eq (intervalIntegral.integral_congr (fun x hx =>
    (ramp_one bc (show c ≤ x by rw [Set.uIcc_of_le c1.le] at hx; exact hx.1)).symm))

theorem ramp_integral_upper (bp : 0 < b) (bc : b < c) (c1 : c < 1) :
    (∫ x in (0:ℝ)..1, ramp b c x) ≤ Real.log (1/b) := by
  have co := ramp_continuous bp bc
  have zero : (∫ x in (0:ℝ)..b, ramp b c x) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..b, (0:ℝ) := intervalIntegral.integral_congr (fun x hx =>
        ramp_zero bc (show x ≤ b by rw [Set.uIcc_of_le bp.le] at hx; exact hx.2))
      _ = _ := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (co.intervalIntegrable 0 b) (co.intervalIntegrable b 1),zero,zero_add,
    ← integral_one_div_of_pos bp one_pos]
  have b1 := (bc.trans c1).le
  have inv : ContinuousOn (fun x : ℝ => 1/x) (Set.uIcc b 1) := by
    rw [Set.uIcc_of_le b1]
    exact continuousOn_const.div continuousOn_id (fun _ hx => (bp.trans_le hx.1).ne')
  apply intervalIntegral.integral_mono_on b1 (co.intervalIntegrable b 1) inv.intervalIntegrable
  intro x hx
  simpa only [cut,if_pos hx.1] using ramp_upper bp bc x

end SafeMoments
#print axioms SafeMoments.ramp_integral_lower
#print axioms SafeMoments.ramp_integral_upper
