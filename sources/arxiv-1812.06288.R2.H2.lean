import OMAReductions.R_arxiv_1812_06288_R2

/-! Credit: @Deldor14. Every line in the induced space comes from an
old line by restriction. Tight cardinalities force equality and injectivity. -/
open Set OMA.S_arxiv_1812_06288

theorem OMA.solution : OMA.R_arxiv_1812_06288_R2.H2 := by
  classical
  intro V _ _ p small many
  let W := {x : V // x ≠ p}
  let cut := fun L : Set V => (Subtype.val : W → V) ⁻¹' L
  have sub : lines W ⊆ cut '' lines V := by
    rintro _ ⟨x,y,ne,rfl⟩
    exact ⟨line x.val y.val, ⟨x.val,y.val,fun e => ne (Subtype.ext e),rfl⟩,rfl⟩
  have lo := ncard_le_ncard sub
  have hi : (cut '' lines V).ncard ≤ (lines V).ncard := ncard_image_le
  change Fintype.card V - 1 ≤ (lines W).ncard at many
  have eq := eq_of_subset_of_ncard_le sub (by omega)
  refine ⟨by omega,?_,injOn_of_ncard_image_eq (by omega : (cut '' lines V).ncard = (lines V).ncard),sub⟩
  intro L hL
  change cut L ∈ lines W
  rw [eq]
  exact mem_image_of_mem cut hL
