import OMAReductions.R_wp_connellys_blooming_conjecture_R2

-- Credit: @Deldor14
open OMA.S_wp_connellys_blooming_conjecture
open Set

/-- A folded net over a full-dimensional hull carries four material points
whose images form an affine frame of genuine extreme vertices. The input
list may also contain redundant points in the interior or on edges. -/
lemma OMA.folded_extreme_frame (vertices : Finset Space)
    (hi : (interior (convexHull ℝ (vertices : Set Space))).Nonempty)
    {D : Set Paper} {folded flat : Paper → Space}
    (hn : IsNet (convexHull ℝ (vertices : Set Space)) D folded flat) :
    ∃ b : AffineBasis (Fin 4) ℝ Space, ∃ p : Fin 4 → Paper,
      ∀ i, p i ∈ D ∧ folded (p i) = b i ∧ b i ∈ vertices ∧
        b i ∈ (convexHull ℝ (vertices : Set Space)).extremePoints ℝ := by
  classical
  let P := convexHull ℝ (vertices : Set Space)
  let E := P.extremePoints ℝ
  have sub : E ⊆ (vertices : Set Space) := extremePoints_convexHull_subset
  have fe : E.Finite := vertices.finite_toSet.subset sub
  have cp : IsCompact P := vertices.finite_toSet.isCompact_convexHull ℝ
  have hull : convexHull ℝ E = P := by
    have h : closure (convexHull ℝ E) = P :=
      closure_convexHull_extremePoints cp (convex_convexHull ℝ _)
    rwa [(fe.isCompact_convexHull ℝ).isClosed.closure_eq] at h
  have span : affineSpan ℝ E = ⊤ := by
    apply affineSpan_eq_top_of_nonempty_interior
    rw [hull]
    exact hi
  obtain ⟨s, hs, b, hb⟩ := AffineBasis.exists_affine_subbasis span
  let _ : Fintype s := (fe.subset hs).fintype
  have card : Fintype.card s = Fintype.card (Fin 4) := by
    simpa [Space] using b.card_eq_finrank_add_one
  let e := Fintype.equivOfCardEq card
  have he (i : Fin 4) : b.reindex e i ∈ E := by
    rw [AffineBasis.reindex_apply, hb]
    exact hs (e.symm i).property
  have lift (i : Fin 4) : ∃ x ∈ D, folded x = b.reindex e i := by
    change b.reindex e i ∈ folded '' D
    rw [hn.2.1]
    exact ⟨subset_closure (he i).1, fun h =>
      Set.disjoint_left.mp (disjoint_interior_extremePoints P) h (he i)⟩
  choose p hp heq using lift
  exact ⟨b.reindex e, p, fun i => ⟨hp i, heq i, sub (he i), he i⟩⟩

theorem OMA.solution : OMA.R_wp_connellys_blooming_conjecture_R2.H2 := by
  intro vertices empty P hi D folded flat hn
  obtain ⟨b, p, h⟩ := OMA.folded_extreme_frame vertices hi hn
  exact (empty ⟨b 0, (h 0).2.2.1⟩).elim
