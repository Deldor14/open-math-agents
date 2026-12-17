import OMAReductions.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2

-- Credit: @Deldor14
open ZetaZeros

theorem OMA.solution : OMA.R_riemannZeta_distinct_prop_one_hundred_R2_H2_R2.H1 := by
  intro T hT
  have hfin : (nontrivialZeros riemannZeta T (2 * T)).Finite := by
    have hball := Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1 + 2 * T)
    refine (Metric.finite_isBounded_inter_isClosed isDiscrete_riemannZetaZeros
      hball isClosed_riemannZetaZeros).subset ?_
    rintro z ⟨hz, hr, hr', hi, hi'⟩
    refine ⟨?_, mem_riemannZetaZeros.mpr hz⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (Complex.norm_le_abs_re_add_abs_im z).trans
    rw [abs_of_pos hr, abs_of_pos (lt_trans (by linarith : 0 < T) hi)]
    exact add_le_add hr'.le hi'
  unfold Ns Nd
  exact Set.ncard_le_ncard (fun _ hz => hz.1) hfin
