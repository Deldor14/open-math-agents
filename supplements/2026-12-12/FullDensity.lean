import HarmonicDichotomy

namespace SafeDensity
open Finset Filter Real Topology SafeWindows SafeDichotomy OMA.S_oeis_a066868
open scoped Classical ENNReal

noncomputable def normMass (a m T : ℕ) := solvedMass a m T / Real.log (Real.log T)

theorem full_density (a m : ℕ) (hm : 0 < m) :
    Tendsto (fun T => ENNReal.ofReal (normMass a m T)) atTop
      (𝓝 (({k | Eligible a m k}.encard : ℝ≥0∞)/(m.totient : ℝ≥0∞))) := by
  rcases Set.finite_or_infinite {k | Eligible a m k} with h|h
  · have eq := finiteClass a m hm h.toFinset (fun k => h.mem_toFinset)
    have pos : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
    simpa [normMass,h.encard_eq_coe_toFinset_card,ENNReal.ofReal_div_of_pos pos]
      using ENNReal.tendsto_ofReal eq
  have large : UnboundedIndices a m := by
    intro L
    by_contra! no
    apply h
    apply (Set.finite_Iic L).subset
    exact fun k hk => le_of_not_gt fun gt => no k gt hk
  rw [Set.encard_eq_top_iff.mpr h,ENat.toENNReal_top,ENNReal.top_div_of_ne_top
    (ENNReal.natCast_ne_top _)]
  exact ENNReal.tendsto_ofReal_atTop.comp (ratio_growth a m hm large)

theorem all_safe_density :
    Tendsto (fun T => ENNReal.ofReal (normMass 0 1 T)) atTop
      (𝓝 ((Set.ofPred IsSafePrime).encard : ℝ≥0∞)) := by
  rcases Set.finite_or_infinite (Set.ofPred IsSafePrime) with h|h
  · simpa [normMass,h.encard_eq_coe_toFinset_card] using ENNReal.tendsto_ofReal (safe_finite h)
  rw [Set.encard_eq_top_iff.mpr h,ENat.toENNReal_top]
  exact ENNReal.tendsto_ofReal_atTop.comp (harmonic_safe.mp h)

theorem covered_iff_zero (a : ℕ) :
    Covered a ↔ ∃ m, 0 < m ∧ Tendsto (normMass a m) atTop (𝓝 0) := by
  constructor
  · intro h
    obtain ⟨m,hm,bad⟩ := (cover_iff_punctured a).mp h
    have none (k : ℕ) : k ∈ (∅ : Finset ℕ) ↔ Eligible a m k := by
      simp only [notMem_empty,false_iff]
      intro e
      obtain ⟨n,gt,mod,hk,pr,_⟩ := e a
      exact bad n mod gt.ne' k hk pr
    exact ⟨m,hm,by unfold normMass; simpa using finiteClass a m hm ∅ none⟩
  rintro ⟨m,hm,lim⟩
  by_contra bad
  have high : Tendsto (normMass a m) atTop atTop :=
    ratio_growth a m hm (rich_of_not_covered bad m hm)
  obtain ⟨T,lo,hi⟩ := ((lim.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))).and
    (high.eventually (eventually_ge_atTop 1))).exists
  exact lo.not_ge hi

end SafeDensity
#print axioms SafeDensity.full_density
#print axioms SafeDensity.all_safe_density
#print axioms SafeDensity.covered_iff_zero
