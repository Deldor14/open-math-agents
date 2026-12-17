import OMAReductions.R_opg_star_chromatic_index_of_cubic_graphs_R3

/-! Credit: @Deldor14. The two sets of neighbors need not be disjoint.
A parallel edge may occur on both sides, which only helps the bound. -/
theorem OMA.solution : OMA.R_opg_star_chromatic_index_of_cubic_graphs_R3.H2 := by
  intro n m G sub x
  classical
  obtain ⟨u,v,h⟩ := G.exists_isLink_of_mem_edgeSet x.property
  let S (i : Fin n) := G.incidenceSet i \ {x.val}
  have size (i) (hi : G.Inc x.val i) : (S i).ncard ≤ 2 := by
    have d : (S i).ncard + 1 = (G.incidenceSet i).ncard :=
      Set.ncard_sdiff_singleton_add_one (show x.val ∈ G.incidenceSet i from hi)
    have := sub i
    omega
  let T := {e : G.edgeSet | e.val ∈ S u ∪ S v}
  refine ⟨(Set.toFinite T).toFinset, ?_, ?_⟩
  · rw [← Set.ncard_eq_toFinset_card, ← Set.ncard_image_of_injective T Subtype.val_injective]
    have incl : Subtype.val '' T ⊆ S u ∪ S v := by
      rintro _ ⟨e,he,rfl⟩
      exact he
    exact (Set.ncard_le_ncard incl).trans ((Set.ncard_union_le _ _).trans
      (Nat.add_le_add (size u h.inc_left) (size v h.inc_right)))
  · rintro y ne ⟨i,hx,hy⟩
    rw [Set.Finite.mem_toFinset]
    have ny : y.val ≠ x.val := fun e => ne (Subtype.ext e.symm)
    rcases hx.eq_or_eq_of_isLink h with rfl | rfl
    · exact Or.inl ⟨hy,ny⟩
    · exact Or.inr ⟨hy,ny⟩
