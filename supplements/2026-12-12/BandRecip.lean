import MomentWeighted

namespace SafeMoments
open SafeDensity Real Filter Topology MeasureTheory Finset
variable {g : ℕ → ℝ} {a b x : ℝ}

noncomputable def clipped (b x : ℝ) :=
  max (Real.exp (-1)) (min (Real.exp (-b)) x)

noncomputable def profile (b x : ℝ) := 1 / (clipped b x * (-Real.log (clipped b x)))

theorem clipped_positive (b x : ℝ) : 0 < clipped b x :=
  (Real.exp_pos _).trans_le (le_max_left _ _)

theorem clipped_lt (bp : 0 < b) (x : ℝ) : clipped b x < 1 :=
  max_lt (Real.exp_lt_one_iff.mpr (by norm_num)) ((min_le_left _ _).trans_lt
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr bp)))

theorem profile_continuous (bp : 0 < b) : Continuous (profile b) := by
  have cc : Continuous (clipped b) := by unfold clipped; fun_prop
  have lg := cc.log (fun x => (clipped_positive b x).ne')
  exact continuous_const.div (cc.mul lg.neg) (fun x =>
    (mul_pos (clipped_positive _ _) (neg_pos.mpr
      (Real.log_neg (clipped_positive _ _) (clipped_lt bp _)))).ne')

theorem profile_nonneg (bp : 0 < b) (x : ℝ) : 0 ≤ profile b x :=
  div_nonneg zero_le_one (mul_nonneg (clipped_positive _ _).le
    (neg_nonneg.mpr (Real.log_neg (clipped_positive _ _) (clipped_lt bp _)).le))

theorem profile_eq (hx : x ∈ Set.Icc (Real.exp (-1)) (Real.exp (-b))) :
    profile b x = 1 / (x * (-Real.log x)) := by
  unfold profile clipped
  rw [min_eq_right hx.2,max_eq_right hx.1]

theorem profile_integral (bp : 0 < b) (b1 : b < 1) :
    (∫ z in Real.exp (-1)..Real.exp (-b), profile b z) = -Real.log b := by
  have eq : ∀ x ∈ Set.uIcc (Real.exp (-1)) (Real.exp (-b)),
      HasDerivAt (fun z : ℝ => -Real.log (-Real.log z)) (profile b x) x := by
    intro x hx
    rw [Set.uIcc_of_le (Real.exp_le_exp.mpr (neg_le_neg b1.le))] at hx
    have xp := (Real.exp_pos _).trans_le hx.1
    have xl := Real.log_neg xp (hx.2.trans_lt (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr bp)))
    have deriv := ((Real.hasDerivAt_log xp.ne').neg.log (neg_pos.mpr xl).ne').neg
    rw [profile_eq hx]
    convert! deriv using 1
    simp only [Pi.neg_apply]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt eq
    ((profile_continuous bp).intervalIntegrable _ _)]
  simp

theorem profile_wt (g : ℕ → ℝ) (bp : 0 < b) {n T : ℕ} (ht : 1 < T)
    (hn : n ∈ Icc 1 T) (gt : (T:ℝ)^b < (n:ℝ)) :
    profile b (point ((Real.log T)⁻¹) n) *
      wt (fun q => g q * Real.log q) ((Real.log T)⁻¹) n = g n / (n:ℝ) := by
  have np : 0 < n := (mem_Icc.mp hn).1
  have low : Real.exp (-1) ≤ point ((Real.log T)⁻¹) n := by
    apply (point_iff np ht 1).mpr
    rw [Real.rpow_one]
    exact_mod_cast (mem_Icc.mp hn).2
  have high := lt_of_not_ge (mt (point_iff np ht b).mp (not_le_of_gt gt))
  have n0 : 0 < (n:ℝ) := by exact_mod_cast np
  have t1 : (1:ℝ) < T := by exact_mod_cast ht
  have nl := Real.log_pos ((Real.one_lt_rpow t1 bp).trans gt)
  have tl := Real.log_pos t1
  rw [profile_eq ⟨low,high.le⟩]
  unfold point wt
  rw [Real.log_rpow n0,Real.rpow_neg n0.le,Real.rpow_add n0,Real.rpow_one]
  field_simp

theorem reciprocal_limit (pos : ∀ n, 0 ≤ g n)
    (h : Residue (fun n => g n * Real.log n) a) (ap : 0 ≤ a)
    (bp : 0 < b) (b1 : b < 1) :
    Tendsto (fun T : ℕ => ∑ n ∈ Icc 1 T with (T:ℝ)^b < (Nat.cast n:ℝ),
        g n / (n:ℝ)) atTop (𝓝 (a * (-Real.log b))) := by
  have nn (n : ℕ) : 0 ≤ g n * Real.log n := by
    rcases n.eq_zero_or_pos with rfl|hn
    · simp
    exact mul_nonneg (pos n) (Real.log_nonneg (by exact_mod_cast hn))
  have lim := band_limit nn h ap (profile_continuous bp) (profile_nonneg bp) bp b1
  rw [profile_integral bp b1] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 1] with T ht
  exact sum_congr rfl fun n hn => profile_wt g bp ht (mem_filter.mp hn).1 (mem_filter.mp hn).2

end SafeMoments
#print axioms SafeMoments.reciprocal_limit
