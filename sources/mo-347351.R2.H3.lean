import OMAReductions.R_mo_347351_R2

/-! Credit: @Deldor14. Finite weighted configurations include repeated
sites and zero weights. No regularity of the kernel is required. -/
open MeasureTheory OMA.S_mo_347351

theorem OMA.solution : OMA.R_mo_347351_R2.H3 := by
  intro K k v b hb hs
  let ν := ∑ i, ENNReal.ofReal (b i) • Measure.dirac (v i)
  have quad (g : Sphere → ℝ) : (∫ y, g y ∂ν) = ∑ i, b i * g (v i) := by
    unfold ν
    rw [integral_finsetSum_measure]
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hb i), smul_eq_mul]
    · exact fun i _ => (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  refine ⟨ν, isProbabilityMeasure_iff.mpr ?_, ?_⟩
  · unfold ν
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hb i), hs, ENNReal.ofReal_one]
  · rw [quad]
    exact Finset.sum_congr rfl fun i _ => congrArg (b i * ·) (quad (K (v i)))
