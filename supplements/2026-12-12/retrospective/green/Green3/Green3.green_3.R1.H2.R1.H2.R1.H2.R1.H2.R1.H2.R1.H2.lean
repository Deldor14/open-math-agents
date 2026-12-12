import OMAReductions.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Reflections of the middle prefix. Original Lean proof by @Deldor14. -/

open Finset

/-- A translate and a reflection of the first two windows both fit beside the third.
The only resulting overlaps are local differences of length d. -/
private lemma reflection_count (T : Finset ℕ) (a u k d : ℕ)
    (hmin : ∀ x ∈ T, a ≤ x) (hu : u ∈ T) (hd : d < 2*a)
    (hk₁ : u+2*a ≤ k+1) (hk₂ : k < u+3*a)
    (hn₁ : ∀ x ∈ T, ∀ y ∈ T, x+y ≠ k)
    (hn₂ : ∀ x ∈ T, ∀ y ∈ T, x+y+d ≠ k) :
    (T.filter (· < u)).card + 1 + (T.filter (· < u+a)).card + (T.filter (· < u+2*a)).card ≤
      u+a + ((T.filter (· ≤ u)).filter (fun x => x+d ∈ T)).card := by
  classical
  let U := T.filter (· ≤ u)
  let V := T.filter (· < u+a)
  let R := T.filter (· < u+2*a)
  let P := U.image (· + d)
  let Q := V.image (k - ·)
  have hP : P.card = U.card := card_image_of_injective _ (add_left_injective d)
  have hQ : Q.card = V.card := card_image_iff.mpr (by
    intro x hx y hy he
    have hx' := (mem_filter.mp hx).2
    have hy' := (mem_filter.mp hy).2
    change k-x = k-y at he
    omega)
  have hpq : Disjoint P Q := by
    apply disjoint_left.mpr
    intro z hp hq
    obtain ⟨x,hx,hex⟩ := mem_image.mp hp
    obtain ⟨y,hy,hey⟩ := mem_image.mp hq
    obtain ⟨hxT,_⟩ := mem_filter.mp hx
    obtain ⟨hyT,hyl⟩ := mem_filter.mp hy
    exact hn₂ x hxT y hyT (by omega)
  have hqr : Disjoint Q R := by
    apply disjoint_left.mpr
    intro z hq hr
    obtain ⟨y,hy,hey⟩ := mem_image.mp hq
    obtain ⟨hyT,hyl⟩ := mem_filter.mp hy
    exact hn₁ z (mem_filter.mp hr).1 y hyT (by omega)
  have hr : (P ∪ Q) ∪ R ⊆ Ico a (u+2*a) := by
    intro z hz
    rcases mem_union.mp hz with h | h
    · rcases mem_union.mp h with hp | hq
      · obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
        obtain ⟨hxT,hxu⟩ := mem_filter.mp hx
        have := hmin x hxT
        exact mem_Ico.mpr ⟨by omega,by omega⟩
      · obtain ⟨y,hy,rfl⟩ := mem_image.mp hq
        obtain ⟨hyT,hyl⟩ := mem_filter.mp hy
        have := hmin y hyT
        exact mem_Ico.mpr ⟨by omega,by omega⟩
    · obtain ⟨hzT,hzl⟩ := mem_filter.mp h
      exact mem_Ico.mpr ⟨hmin z hzT,hzl⟩
  have hpR : (P ∪ Q) ∩ R ⊆ (U.filter (fun x => x+d ∈ T)).image (· + d) := by
    intro z hz
    obtain ⟨hp,hr⟩ := mem_inter.mp hz
    rcases mem_union.mp hp with h | h
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,(mem_filter.mp hr).1⟩,rfl⟩
    · exact False.elim (disjoint_left.mp hqr h hr)
  have hcard := card_le_card hr
  have hcap := card_le_card hpR
  rw [Nat.card_Ico] at hcard
  rw [card_image_of_injective _ (add_left_injective d)] at hcap
  have htotal := card_union_add_card_inter (P ∪ Q) R
  rw [card_union_of_disjoint hpq,hP,hQ] at htotal
  have hU : U = insert u (T.filter (· < u)) := by
    ext x
    simp only [U,mem_filter,mem_insert]
    constructor
    · rintro ⟨hx,hxu⟩
      by_cases he : x=u
      · exact Or.inl he
      · exact Or.inr ⟨hx,by omega⟩
    · rintro (rfl | ⟨hx,hxu⟩)
      · exact ⟨hu,le_rfl⟩
      · exact ⟨hx,hxu.le⟩
  have hcU : U.card = (T.filter (· < u)).card+1 := by rw [hU,card_insert_of_notMem (by simp)]
  rw [hcU] at htotal
  change _ ≤ u+a + (U.filter (fun x => x+d ∈ T)).card
  change (T.filter (· < u)).card + 1 + V.card + R.card ≤ _
  omega

theorem OMA.solution : OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  exact reflection_count
