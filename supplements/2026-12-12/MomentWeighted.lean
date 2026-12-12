import MomentCut

namespace SafeMoments
open SafeDensity Real Filter Topology MeasureTheory Finset
variable {f : ℕ → ℝ} {a : ℝ} {P : ℝ → ℝ} {b c x : ℝ}

noncomputable def lowerCut (P : ℝ → ℝ) (r x : ℝ) := if r ≤ x then P x else 0
noncomputable def bridge (P : ℝ → ℝ) (b c x : ℝ) :=
  P x * max 0 (min 1 ((x-b)/(c-b)))

theorem bridge_continuous (co : Continuous P) (bc : b < c) : Continuous (bridge P b c) := by
  have ne := sub_ne_zero.mpr bc.ne'
  unfold bridge
  fun_prop

theorem bridge_zero (P : ℝ → ℝ) (bc : b < c) (xb : x ≤ b) : bridge P b c x = 0 := by
  unfold bridge
  have n := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr xb) (sub_nonneg.mpr bc.le)
  rw [max_eq_left ((min_le_right _ _).trans n),mul_zero]

theorem bridge_one (P : ℝ → ℝ) (bc : b < c) (cx : c ≤ x) : bridge P b c x = P x := by
  unfold bridge
  have l := (one_le_div (sub_pos.mpr bc)).mpr (by linarith : c - b ≤ x - b)
  rw [min_eq_left l,max_eq_right zero_le_one,mul_one]

theorem bridge_below (nn : ∀ x, 0 ≤ P x) (bc : b < c) (x : ℝ) :
    bridge P b c x ≤ lowerCut P b x := by
  unfold lowerCut
  split
  · exact mul_le_of_le_one_right (nn _) (max_le zero_le_one (min_le_left _ _))
  next h => exact (bridge_zero P bc (le_of_not_ge h)).le

theorem bridge_above (nn : ∀ x, 0 ≤ P x) (bc : b < c) (x : ℝ) :
    lowerCut P c x ≤ bridge P b c x := by
  unfold lowerCut
  split
  next h => exact (bridge_one P bc h).symm.le
  exact mul_nonneg (nn _) (le_max_left _ _)

theorem bridge_integral_lower (co : Continuous P) (nn : ∀ x, 0 ≤ P x)
    (bp : 0 < b) (bc : b < c) (c1 : c < 1) :
    (∫ x in c..1, P x) ≤ ∫ x in (0:ℝ)..1, bridge P b c x := by
  have g := bridge_continuous co bc
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (g.intervalIntegrable 0 c) (g.intervalIntegrable c 1)]
  apply le_add_of_nonneg_of_le (intervalIntegral.integral_nonneg_of_forall (bp.trans bc).le
    (fun x => mul_nonneg (nn _) (le_max_left _ _)))
  exact le_of_eq (intervalIntegral.integral_congr (fun x hx =>
    (bridge_one P bc (show c ≤ x by rw [Set.uIcc_of_le c1.le] at hx; exact hx.1)).symm))

theorem bridge_integral_upper (co : Continuous P) (nn : ∀ x, 0 ≤ P x)
    (bp : 0 < b) (bc : b < c) (c1 : c < 1) :
    (∫ x in (0:ℝ)..1, bridge P b c x) ≤ ∫ x in b..1, P x := by
  have g := bridge_continuous co bc
  have zero : (∫ x in (0:ℝ)..b, bridge P b c x) = 0 := by
    calc
      _ = ∫ _ in (0:ℝ)..b, (0:ℝ) := intervalIntegral.integral_congr (fun x hx =>
        bridge_zero P bc (show x ≤ b by rw [Set.uIcc_of_le bp.le] at hx; exact hx.2))
      _ = _ := by simp
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (g.intervalIntegrable 0 b) (g.intervalIntegrable b 1),zero,zero_add]
  apply intervalIntegral.integral_mono_on (bc.trans c1).le (g.intervalIntegrable b 1)
    (co.intervalIntegrable b 1)
  exact fun x _ => mul_le_of_le_one_right (nn _) (max_le zero_le_one (min_le_left _ _))

theorem lowerCut_sm (pos : ∀ n, 0 ≤ f n) (h : Residue f a) (co : Continuous P)
    (nn : ∀ x, 0 ≤ P x) (r : ℝ) {u : ℝ} (up : 0 < u) :
    Summable (fun n => lowerCut P r (point u n) * wt f u n) := by
  apply Summable.of_nonneg_of_le _ _ (continuous_sm pos h co up)
  · intro n
    apply mul_nonneg _ (wt_nonneg pos up n)
    unfold lowerCut
    split
    · exact nn _
    exact le_rfl
  intro n
  apply mul_le_mul_of_nonneg_right _ (wt_nonneg pos up _)
  unfold lowerCut
  split
  · exact le_rfl
  exact nn _

theorem lowerCut_limit (coP : Continuous P) (nn : ∀ x, 0 ≤ P x) (pos : ∀ n, 0 ≤ f n) (h : Residue f a) (ap : 0 ≤ a)
    {r : ℝ} (rp : 0 < r) (r1 : r < 1) :
    Tendsto (test f (lowerCut P r)) (𝓝[>] (0:ℝ)) (𝓝 (a * (∫ z in r..1, P z))) := by
  have co : ContinuousAt (fun x : ℝ => a * (∫ z in x..1, P z)) r := by
    apply continuousAt_const.mul
    exact (intervalIntegral.integral_hasDerivAt_left (coP.intervalIntegrable r 1)
      coP.stronglyMeasurable.stronglyMeasurableAtFilter coP.continuousAt).continuousAt
  apply tendsto_order.mpr
  constructor
  · intro y hy
    have le : ∀ᶠ c : ℝ in 𝓝[>] r, y < a * (∫ z in c..1, P z) :=
      co.continuousWithinAt.tendsto.eventually (lt_mem_nhds hy)
    have lt : ∀ᶠ c : ℝ in 𝓝[>] r, c < 1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds r1)
    obtain ⟨c,gt,hc,cy⟩ := (Filter.Eventually.and (show ∀ᶠ c : ℝ in 𝓝[>] r, r < c from self_mem_nhdsWithin) (lt.and le)).exists
    have rc : r < c := gt
    have lim := continuous_test pos h ap (bridge_continuous coP rc)
    have big := cy.trans_le (mul_le_mul_of_nonneg_left (bridge_integral_lower coP nn rp rc hc) ap)
    filter_upwards [self_mem_nhdsWithin,lim.lim.eventually (lt_mem_nhds big)] with u hu hi
    have up : 0 < u := hu
    exact lt_of_lt_of_le hi (compare pos (fun x _ => bridge_below nn rc x) up
      (lim.sm up) (lowerCut_sm pos h coP nn r up))
  intro y hy
  have le : ∀ᶠ b : ℝ in 𝓝[<] r, a * (∫ z in b..1, P z) < y :=
    co.continuousWithinAt.tendsto.eventually (gt_mem_nhds hy)
  have lt : ∀ᶠ b : ℝ in 𝓝[<] r, 0 < b := mem_nhdsWithin_of_mem_nhds (lt_mem_nhds rp)
  obtain ⟨b,lt,bp,by'⟩ := (Filter.Eventually.and (show ∀ᶠ b : ℝ in 𝓝[<] r, b < r from self_mem_nhdsWithin) (lt.and le)).exists
  have br : b < r := lt
  have lim := continuous_test pos h ap (bridge_continuous coP br)
  have small := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (bridge_integral_upper coP nn bp br r1) ap) by'
  filter_upwards [self_mem_nhdsWithin,lim.lim.eventually (gt_mem_nhds small)] with u hu hi
  have up : 0 < u := hu
  exact lt_of_le_of_lt (compare pos (fun x _ => bridge_above nn br x) up
    (lowerCut_sm pos h coP nn r up) (lim.sm up)) hi

end SafeMoments
#print axioms SafeMoments.lowerCut_limit

namespace SafeMoments
open SafeDensity Real Filter Topology MeasureTheory Finset
variable {f : ℕ → ℝ} {a : ℝ} {P : ℝ → ℝ} {b : ℝ}

theorem band_sum (pos : ∀ n, 0 ≤ f n) (h : Residue f a) (co : Continuous P)
    (nn : ∀ x, 0 ≤ P x) (bp : 0 < b) (b1 : b < 1) {T : ℕ} (tp : 1 < T) :
    let u := (Real.log T)⁻¹
    test f (lowerCut P (Real.exp (-1))) u - test f (lowerCut P (Real.exp (-b))) u =
      ∑ n ∈ Icc 1 T with (T:ℝ)^b < (Nat.cast n:ℝ), P (point u n) * wt f u n := by
  intro u
  have t1 : (1:ℝ) < T := by exact_mod_cast tp
  have up : 0 < u := inv_pos.mpr (Real.log_pos t1)
  have bound : (T:ℝ)^b ≤ (T:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le t1.le b1.le
  unfold test
  rw [← (lowerCut_sm pos h co nn (Real.exp (-1)) up).tsum_sub
    (lowerCut_sm pos h co nn (Real.exp (-b)) up),tsum_eq_sum (s:=Icc 1 T),sum_filter]
  · apply sum_congr rfl
    intro n hn
    obtain ⟨np,le⟩ := mem_Icc.mp hn
    have low : Real.exp (-1) ≤ point u n := by
      apply (point_iff np tp 1).mpr
      rw [Real.rpow_one]
      exact_mod_cast le
    unfold lowerCut
    rw [if_pos low]
    by_cases small : (n:ℝ) ≤ (T:ℝ)^b
    · rw [if_pos ((point_iff np tp b).mpr small),if_neg (not_lt.mpr small),sub_self]
    rw [if_neg (mt (point_iff np tp b).mp small),if_pos (lt_of_not_ge small),zero_mul,sub_zero]
  intro n hn
  rcases n.eq_zero_or_pos with rfl|np
  · have ne : 1+u ≠ 0 := by positivity
    simp [wt,Real.zero_rpow ne]
  have no : ¬ (n:ℝ) ≤ (T:ℝ) := by
    intro le
    exact hn (mem_Icc.mpr ⟨np,by exact_mod_cast le⟩)
  have big : ¬ Real.exp (-1) ≤ point u n := by
    rw [show u=(Real.log T)⁻¹ by rfl,point_iff np tp 1,Real.rpow_one]
    exact no
  have large : ¬ Real.exp (-b) ≤ point u n := fun le => no (((point_iff np tp b).mp le).trans bound)
  simp only [lowerCut,if_neg big,if_neg large,zero_mul,sub_self]

theorem band_limit (pos : ∀ n, 0 ≤ f n) (h : Residue f a) (ap : 0 ≤ a)
    (co : Continuous P) (nn : ∀ x, 0 ≤ P x) (bp : 0 < b) (b1 : b < 1) :
    Tendsto (fun T : ℕ => ∑ n ∈ Icc 1 T with (T:ℝ)^b < (Nat.cast n:ℝ),
        P (point ((Real.log T)⁻¹) n) * wt f ((Real.log T)⁻¹) n)
      atTop (𝓝 (a * ∫ z in Real.exp (-1)..Real.exp (-b), P z)) := by
  have t : Tendsto (fun T : ℕ => (Real.log T)⁻¹) atTop (𝓝[>] (0:ℝ)) :=
    tendsto_inv_atTop_nhdsGT_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have l := lowerCut_limit co nn pos h ap (Real.exp_pos (-1))
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr one_pos))
  have r := lowerCut_limit co nn pos h ap (Real.exp_pos (-b))
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr bp))
  have lim := (l.sub r).comp t
  rw [← mul_sub,← intervalIntegral.integral_add_adjacent_intervals
    (co.intervalIntegrable (Real.exp (-1)) (Real.exp (-b)))
    (co.intervalIntegrable (Real.exp (-b)) 1),add_sub_cancel_right] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 1] with T ht
  exact band_sum pos h co nn bp b1 ht

end SafeMoments
#print axioms SafeMoments.band_limit
