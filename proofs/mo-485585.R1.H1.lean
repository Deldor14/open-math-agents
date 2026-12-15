import OMAReductions.R_mo_485585_R1

open MeasureTheory ProbabilityTheory

/-- Pull a centered heat ball back to the fixed standard normal law. -/
private lemma heatBallMass (y r t : ℝ) (ht : 0 < t) :
    ENNReal.ofReal (∫ x in Metric.ball y r, gaussianPDFReal y (Real.toNNReal (2*t)) x) =
      gaussianReal 0 1 {z : ℝ | Real.sqrt (2*t) * |z| < r} := by
  have hp : 0 < 2*t := by positivity
  have hv : Real.toNNReal (2*t) ≠ 0 := (Real.toNNReal_pos.mpr hp).ne'
  have he : (gaussianReal 0 1).map (fun z : ℝ => Real.sqrt (2*t) * z + y) =
      gaussianReal y (Real.toNNReal (2*t)) := by
    change (gaussianReal 0 1).map ((· + y) ∘ (Real.sqrt (2*t) * ·)) = _
    rw [← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
      gaussianReal_map_add_const, mul_zero, zero_add, mul_one]
    congr 1
    ext
    exact (Real.sq_sqrt hp.le).trans (Real.coe_toNNReal _ hp.le).symm
  rw [← gaussianReal_apply_eq_integral y hv, ← he,
    Measure.map_apply (by fun_prop) measurableSet_ball]
  congr 1
  ext z
  simp only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq, add_sub_cancel_right,
    abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), Set.mem_ofPred_eq]

theorem OMA.solution : OMA.R_mo_485585_R1.H1 := by
  intro y r _ s hs t ht hst
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (gaussianPDFReal_nonneg _ _))).mp
  rw [heatBallMass y r t ht, heatBallMass y r s hs]
  apply measure_mono
  intro z hz
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hst (by norm_num : (0 : ℝ) ≤ 2)))
    (abs_nonneg z)) hz
