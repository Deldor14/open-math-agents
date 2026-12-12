import PowerIntervals

namespace SafeMoments
open SafeDensity SafeDichotomy SafeWindows Real Filter Topology MeasureTheory Finset
open scoped Classical

theorem many_outputs (a m k : ℕ) (hm : 0 < m) (ok : Eligible a m k)
    {b : ℝ} (bp : 0 < b) (b1 : b < 1) :
    ∀ᶠ T : ℕ in atTop, ((m.totient:ℝ)⁻¹*(1-b)/2)*(T:ℝ)^b <
      ((outputs a m k b T).card : ℝ) := by
  let c := (m.totient:ℝ)⁻¹*(1-b)
  have phi := Nat.totient_pos.mpr hm
  have cp : 0 < c := mul_pos (by positivity) (sub_pos.mpr b1)
  have lim := first_slice a m k hm ok bp b1.le
  filter_upwards [eventually_gt_atTop 1,lim.eventually (lt_mem_nhds (half_lt_self cp))]
    with T high lo
  have t1 : (1:ℝ) < T := by exact_mod_cast high
  have tp : 0 < (T:ℝ) := by linarith
  have tl := Real.log_pos t1
  have tb : 0 < (T:ℝ)^b := by positivity
  have upper : (∑ q ∈ outputs a m k b T, Real.log q/(q:ℝ)) ≤
      ((outputs a m k b T).card:ℝ) * (Real.log T/(T:ℝ)^b) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply sum_le_sum
    intro q hq
    obtain ⟨le,gt,_⟩ := mem_filter.mp hq
    have q0 := tb.trans gt
    exact (div_le_div_of_nonneg_right
      (Real.log_le_log q0 (by exact_mod_cast (mem_Icc.mp le).2)) q0.le).trans
        (div_le_div_of_nonneg_left tl.le tb gt.le)
  have low := lt_of_lt_of_le ((lt_div_iff₀ tl).mp lo) upper
  apply lt_of_mul_lt_mul_right _ (show 0 ≤ Real.log T/(T:ℝ)^b by positivity)
  rw [mul_assoc, mul_div_cancel₀ _ tb.ne']
  exact low

noncomputable def inputs (a m k : ℕ) (c : ℝ) (T : ℕ) :=
  (Icc 1 T).filter fun n => (T:ℝ)^c < (Nat.cast n:ℝ) ∧ n ≡ a [MOD m] ∧ First n k

private theorem scale {c b : ℝ} (cp : 0 < c) (cb : c < b)
    {d : ℝ} (dp : 0 < d) (K : ℕ) :
    ∀ᶠ T : ℕ in atTop, (T:ℝ)^c < d*(T:ℝ)^b ∧ (T:ℝ)^c + K < (T:ℝ)^b := by
  have tg := (tendsto_rpow_atTop (sub_pos.mpr cb)).comp tendsto_natCast_atTop_atTop
  have tc := (tendsto_rpow_atTop cp).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 1,tg.eventually (eventually_gt_atTop (1/d)),
    tg.eventually (eventually_gt_atTop 2),tc.eventually (eventually_gt_atTop (K:ℝ))]
    with T high big two gt
  have tp : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  change 1/d < (T:ℝ)^(b-c) at big
  change (2:ℝ) < (T:ℝ)^(b-c) at two
  change (K:ℝ) < (T:ℝ)^c at gt
  rw [Real.rpow_sub tp] at big two
  have tc' : 0 < (T:ℝ)^c := by positivity
  refine ⟨?_,?_⟩
  · have := (div_lt_div_iff₀ dp tc').mp big
    linarith
  linarith [(lt_div_iff₀ tc').mp two]

theorem many_inputs (a m k : ℕ) (hm : 0 < m) (ok : Eligible a m k)
    {c : ℝ} (cp : 0 < c) (c1 : c < 1) :
    ∀ᶠ T : ℕ in atTop, (T:ℝ)^c < ((inputs a m k c T).card : ℝ) := by
  obtain ⟨b,cb,b1⟩ := exists_between c1
  have phi := Nat.totient_pos.mpr hm
  have dp : 0 < (m.totient:ℝ)⁻¹*(1-b)/2 :=
    div_pos (mul_pos (by positivity) (sub_pos.mpr b1)) (by norm_num)
  filter_upwards [scale cp cb dp (S k),many_outputs a m k hm ok (cp.trans cb) b1]
    with T bounds high
  apply lt_of_lt_of_le (bounds.1.trans high)
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun q => q - S k)
  · intro q hq
    obtain ⟨le,gt,sq,mod,first⟩ := mem_filter.mp hq
    have larger := bounds.2.trans gt
    have big : (T:ℝ)^c < ((q-S k:ℕ):ℝ) := by
      rw [Nat.cast_sub sq]
      linarith
    have np : 0 < q - S k := by
      exact_mod_cast (lt_of_le_of_lt (by positivity) big : (0:ℝ) < ((q-S k:ℕ):ℝ))
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨np,(Nat.sub_le _ _).trans (mem_Icc.mp le).2⟩,big,mod,first⟩
  intro q hq p hp eq
  have l := (mem_filter.mp hq).2.2.1
  have r := (mem_filter.mp hp).2.2.1
  change q - S k = p - S k at eq
  omega

end SafeMoments
#print axioms SafeMoments.many_inputs
