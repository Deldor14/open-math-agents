import OMAReductions.R_mo_347351_R2

/-! Credit: @Deldor14. Select the first open ball containing each point.
Integrate functions of that measurable choice using its finite image measure. -/
open MeasureTheory OMA.S_mo_347351

private theorem selector {n : ℕ} (u : Fin n → Sphere) (η : ℝ)
    (cover : ∀ y : Sphere, ∃ i, dist y (u i) < η) :
    ∃ p : Sphere → Fin n, Measurable p ∧ ∀ y, dist y (u (p y)) < η := by
  classical
  let R (y : Sphere) (k : ℕ) := ∃ h : k < n, dist y (u ⟨k,h⟩) < η
  have ex (y : Sphere) : ∃ k, R y k := by
    obtain ⟨i,hi⟩ := cover y
    exact ⟨i.val,i.isLt,hi⟩
  have meas : Measurable (fun y => Nat.find (ex y)) := by
    apply measurable_find ex
    intro k
    by_cases h : k < n
    · have eq : {y | R y k} = Metric.ball (u ⟨k,h⟩) η := by
        ext y
        exact ⟨fun ⟨_,hy⟩ => hy, fun hy => ⟨h,hy⟩⟩
      rw [eq]
      exact Metric.isOpen_ball.measurableSet
    · simp [R,h]
  let p (y : Sphere) : Fin n := ⟨Nat.find (ex y), (Nat.find_spec (ex y)).choose⟩
  refine ⟨p, measurable_to_countable (fun y => ?_), fun y => (Nat.find_spec (ex y)).choose_spec⟩
  have eq : p ⁻¹' {p y} = (fun z => Nat.find (ex z)) ⁻¹' {Nat.find (ex y)} := by
    ext z
    exact ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  rw [eq]
  exact meas (measurableSet_singleton _)

theorem OMA.solution : OMA.R_mo_347351_R2.H2 := by
  intro μ hμ K hc n u η cover L minor
  obtain ⟨p,hp,near⟩ := selector u η cover
  let w (i : Fin n) := (μ.map p).real {i}
  have quad (g : Fin n → ℝ) : (∫ y, g (p y) ∂μ) = ∑ i, w i * g i := by
    rw [← integral_map hp.aemeasurable (measurable_of_finite g).aestronglyMeasurable,
      integral_fintype Integrable.of_finite]
    simp only [w,smul_eq_mul]
  have int (g : Fin n → ℝ) : Integrable (fun y => g (p y)) μ :=
    (Integrable.of_finite (μ := μ.map p) (f := g)).comp_measurable hp
  refine ⟨w,fun i => measureReal_nonneg, ?_, ?_, ?_⟩
  · simpa using (quad (fun _ => 1)).symm
  · intro x r s
    let A := {i : Fin n | r - η ≤ dist (u i) x ∧ dist (u i) x ≤ s + η}
    have sub : {y : Sphere | r ≤ dist y x ∧ dist y x ≤ s} ⊆ p ⁻¹' A := by
      intro y hy
      change r ≤ dist y x ∧ dist y x ≤ s at hy
      change r - η ≤ dist (u (p y)) x ∧ dist (u (p y)) x ≤ s + η
      have ha := dist_triangle y (u (p y)) x
      have hb := dist_triangle (u (p y)) y x
      rw [dist_comm (u (p y)) y] at hb
      constructor <;> linarith [near y,hy.1,hy.2]
    refine (measureReal_mono sub).trans ?_
    have hm : MeasurableSet A := Set.toFinite A |>.measurableSet
    rw [← integral_indicator_one (hp hm)]
    have eq : (p ⁻¹' A).indicator (1 : Sphere → ℝ) = fun y => A.indicator 1 (p y) := rfl
    rw [eq,quad]
    exact le_of_eq (Finset.sum_congr rfl fun i _ => by
      by_cases h : r - η ≤ dist (u i) x ∧ dist (u i) x ≤ s + η
      · rw [Set.indicator_of_mem (show i ∈ A from h),if_pos h]; simp
      · rw [Set.indicator_of_notMem (show i ∉ A from h),if_neg h]; simp)
  · have integrableK : Integrable (Function.uncurry K) (μ.prod μ) :=
      hc.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [← quad (fun i => ∑ j, w j * L i j)]
    apply integral_mono (int (fun i => ∑ j, w j * L i j)) integrableK.integral_prod_left
    intro y
    change (∑ j, w j * L (p y) j) ≤ ∫ z, K y z ∂μ
    rw [← quad (L (p y))]
    have cy : Continuous (K y) := hc.comp (continuous_const.prodMk continuous_id)
    exact integral_mono (int (L (p y))) (cy.integrable_of_hasCompactSupport (.of_compactSpace _))
      (fun z => minor _ _ y z (near y) (near z))
