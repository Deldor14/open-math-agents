import OMAReductions.R_mo_347351_R2

/-! Credit: @Deldor14. A punctured neighborhood of an accumulation
point contains an open shell about that point meeting the support. -/
open MeasureTheory OMA.S_mo_347351

theorem OMA.solution : OMA.R_mo_347351_R2.H1 := by
  intro μ hμ hinf
  obtain ⟨x,hx⟩ := hinf.exists_accPt_principal
  refine ⟨x, fun ε he => ?_⟩
  obtain ⟨y,⟨hy,hys⟩,hne⟩ := accPt_iff_nhds.mp hx _ (Metric.ball_mem_nhds x he)
  have hd := dist_pos.mpr hne
  let r := dist y x / 2
  have hr : r < dist y x := half_lt_self hd
  refine ⟨r,half_pos hd,ENNReal.toReal_pos ?_ (measure_ne_top μ _)⟩
  apply ne_of_gt
  apply (Measure.mem_support_iff_forall y).mp hys
  have h₁ := (isOpen_lt continuous_const (continuous_id.dist (continuous_const (y := x)))).mem_nhds hr
  exact Filter.mem_of_superset (Filter.inter_mem h₁ (Metric.isOpen_ball.mem_nhds hy))
    (fun z hz => ⟨le_of_lt hz.1, le_of_lt (Metric.mem_ball.mp hz.2)⟩)
