import OMAReductions.R_mo_460882_R1

/-!
Credit: @Deldor14. Inner regularity as in @yuka30240's desk note
#2485213. With fixed buffer R, the ratio of the two ball volumes
tends to one by Haar scaling.
-/
-- uses note #2485213
open OMA.S_mo_460882 MeasureTheory Metric Filter Topology

theorem OMA.solution : OMA.R_mo_460882_R1.H1 := by
  intro X hX R t hR ht half
  let d := Module.finrank ℝ P2
  have ratio : Tendsto (fun r : ℝ => t * (1 + R / r) ^ d) atTop (𝓝 t) := by
    have hz : Tendsto (fun r : ℝ => R / r) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using (((hz.const_add 1).pow d).const_mul t)
  obtain ⟨r, hr, h⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (ratio.eventually_lt hX.2 half)).exists
  have pos : 0 < volume.real (ball (0 : P2) r) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne
  have scale : volume.real (ball (0 : P2) (r+R)) =
      (1 + R / r) ^ d * volume.real (ball (0 : P2) r) := by
    rw [measureReal_def,measureReal_def,Measure.addHaar_ball_of_pos volume _ (by positivity : 0 < r+R),
      Measure.addHaar_ball_of_pos volume _ hr, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity), ← mul_assoc,
      ← mul_pow]
    rw [show (1 + R / r) * r = r + R by field_simp]
  have lt : t * volume.real (ball (0 : P2) (r+R)) < volume.real (X ∩ ball 0 r) := by
    rw [scale,← mul_assoc]
    exact (lt_div_iff₀ pos).mp h
  have ne : volume (X ∩ ball 0 r) ≠ ⊤ :=
    (measure_mono Set.inter_subset_right |>.trans_lt measure_ball_lt_top).ne
  have nn : 0 ≤ t * volume.real (ball (0 : P2) (r+R)) :=
    mul_nonneg ht.le measureReal_nonneg
  obtain ⟨C,sub,hc,large⟩ := (hX.1.inter measurableSet_ball).exists_lt_isCompact_of_ne_top
    ne ((ENNReal.ofReal_lt_iff_lt_toReal nn ne).mpr lt)
  exact ⟨r,C,hc,sub,(ENNReal.ofReal_lt_iff_lt_toReal nn hc.measure_lt_top.ne).mp large⟩
