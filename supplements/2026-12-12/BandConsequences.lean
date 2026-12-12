import BandDensity

namespace SafeMoments
open SafeDensity SafeDichotomy SafeWindows UniformWindows OMA.S_oeis_a066868
open Real Filter Topology MeasureTheory Finset
open scoped Classical ENNReal

theorem global_window {b : ℝ} (bp : 0 < b) (b1 : b < 1) :
    Tendsto (fun T => ENNReal.ofReal (solvedWindow 0 1 b T)) atTop
      (𝓝 (((Set.ofPred IsSafePrime).encard : ℝ≥0∞)*ENNReal.ofReal (-Real.log b))) := by
  have eq := tendsto_nhds_unique (full_density 0 1 one_pos) all_safe_density
  rw [← eq]
  exact full_window_density _ _ one_pos bp b1

theorem covered_iff_empty_window (a : ℕ) {b : ℝ} (bp : 0 < b) (b1 : b < 1) :
    Covered a ↔ ∃ m : ℕ, 0 < m ∧ Tendsto (solvedWindow a m b) atTop (𝓝 0) := by
  constructor
  · intro h
    obtain ⟨m,hm,bad⟩ := (cover_iff_punctured a).mp h
    have none (k : ℕ) : k ∈ (∅ : Finset ℕ) ↔ Eligible a m k := by
      simp only [notMem_empty,false_iff]
      intro e
      obtain ⟨n,gt,mod,hk,pr,_⟩ := e a
      exact bad n mod gt.ne' k hk pr
    exact ⟨m,hm,by simpa using finite_density a m hm ∅ none bp b1⟩
  rintro ⟨m,hm,lim⟩
  by_contra bad
  have high := unbounded_density a m hm (rich_of_not_covered bad m hm) bp b1
  obtain ⟨T,lo,hi⟩ := ((lim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).and
    (high.eventually (eventually_ge_atTop 1))).exists
  exact lo.not_ge hi

theorem rough_iff_windows {b : ℝ} (bp : 0 < b) (b1 : b < 1) :
    Rough S ↔ ∀ a m : ℕ, 0 < m → Tendsto (solvedWindow a m b) atTop atTop := by
  rw [rough_iff_rich]
  constructor
  · exact fun h a m hm => unbounded_density a m hm (h a m hm) bp b1
  intro h a
  apply rich_of_not_covered
  intro cov
  obtain ⟨m,hm,lim⟩ := (covered_iff_empty_window a bp b1).mp cov
  obtain ⟨T,lo,hi⟩ := ((lim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).and
    ((h a m hm).eventually (eventually_ge_atTop 1))).exists
  exact lo.not_ge hi

end SafeMoments
#print axioms SafeMoments.global_window
#print axioms SafeMoments.covered_iff_empty_window
#print axioms SafeMoments.rough_iff_windows

namespace SafeMoments
open SafeDensity SafeDichotomy SafeWindows UniformWindows OMA.S_oeis_a066868
open Real Filter Topology MeasureTheory Finset
open scoped Classical ENNReal

theorem many_solved (a m : ℕ) (hm : 0 < m) (ok : ∃ k, Eligible a m k)
    {c : ℝ} (cp : 0 < c) (c1 : c < 1) :
    ∀ᶠ T : ℕ in atTop, (T:ℝ)^c < ((solved a m T).card : ℝ) := by
  obtain ⟨k,hk⟩ := ok
  filter_upwards [many_inputs a m k hm hk cp c1] with T ht
  apply ht.trans_le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro n hn
  obtain ⟨le,_,mod,first⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨le,mod,fun bad => bad k first.1 first.2.1⟩

theorem covered_iff_subpower (a : ℕ) {c : ℝ} (cp : 0 < c) (c1 : c < 1) :
    Covered a ↔ ∃ m : ℕ, 0 < m ∧
      ∃ᶠ T : ℕ in atTop, ((solved a m T).card:ℝ) ≤ (T:ℝ)^c := by
  constructor
  · intro h
    obtain ⟨m,hm,bad⟩ := (cover_iff_punctured a).mp h
    refine ⟨m,hm,Filter.Eventually.frequently ?_⟩
    filter_upwards [eventually_ge_atTop 1] with T ht
    have sub : solved a m T ⊆ {a} := by
      intro n hn
      obtain ⟨_,mod,hit⟩ := mem_filter.mp hn
      exact mem_singleton.mpr (by by_contra ne;exact hit (bad n mod ne))
    have low := Real.one_le_rpow (by exact_mod_cast ht : (1:ℝ) ≤ T) cp.le
    apply le_trans _ low
    have sz := card_le_card sub
    rw [card_singleton] at sz
    exact_mod_cast sz
  rintro ⟨m,hm,small⟩
  by_contra no
  obtain ⟨k,_,hk⟩ := rich_of_not_covered no m hm 0
  exact small ((many_solved a m hm ⟨k,hk⟩ cp c1).mono (fun _ gt => gt.not_ge))

theorem log_count (a m : ℕ) (hm : 0 < m) (ok : ∃ k, Eligible a m k) :
    Tendsto (fun T => Real.log ((solved a m T).card)/Real.log T) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro d hd
    obtain ⟨c,low,c1⟩ := exists_between (max_lt hd (show (0:ℝ)<1 by norm_num))
    have cp := (le_max_right d 0).trans_lt low
    filter_upwards [eventually_gt_atTop 1,many_solved a m hm ok cp c1] with T ht gt
    have tp : 1 < (T:ℝ) := by exact_mod_cast ht
    have tp' : 0 < (T:ℝ) := by linarith
    have le := Real.log_lt_log (by positivity) gt
    rw [Real.log_rpow tp'] at le
    exact ((le_max_left _ _).trans_lt low).trans ((lt_div_iff₀ (Real.log_pos tp)).mpr le)
  intro d hd
  filter_upwards [eventually_gt_atTop 1,many_solved a m hm ok (by norm_num : (0:ℝ)<1/2)
    (by norm_num)] with T ht gt
  have tp : 1 < (T:ℝ) := by exact_mod_cast ht
  have small : (solved a m T).card ≤ T := by
    exact (card_filter_le _ _).trans (by simp)
  have q := Real.log_le_log (lt_of_le_of_lt (by positivity) gt)
    (show ((solved a m T).card:ℝ) ≤ T by exact_mod_cast small)
  exact lt_of_le_of_lt ((div_le_one (Real.log_pos tp)).mpr q) hd

end SafeMoments
#print axioms SafeMoments.covered_iff_subpower
#print axioms SafeMoments.log_count
