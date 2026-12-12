import Triangle
open OMA.S_mo_428945 Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Six
open Classical
variable {S D : Finset Space} {a b c x y w : Space}


def Simplex (D : Finset Space) : Prop :=
  ∃ a ∈ D, ∃ b ∈ D, ∃ c ∈ D, ⟪a,b⟫ = 1/2 ∧ ⟪a,c⟫ = 1/2 ∧ ⟪b,c⟫ = 1/2

lemma close (h : Cluster S D) (ha : a ∈ D) (hb : b ∈ D) (e : ⟪a,b⟫ = 1/2) :
    a-b ∈ D := by
  apply (pair h ha hb _).2 e
  intro k
  subst b
  linarith [dot_one h ha]

lemma sector {x y : ℝ} (p : 0 ≤ y) (q : y ≤ x) (bd : x ≤ 1/2)
    (hi : 1/4 ≤ x^2+y^2-x*y) : x = 1/2 ∧ (y=0 ∨ y=1/2) := by
  have r : x = 1/2 := by
    by_contra ne
    nlinarith [mul_nonneg p (sub_nonneg.mpr q),
      mul_pos (sub_pos.mpr (lt_of_le_of_ne bd ne)) (show 0 < 1/2 + x by linarith)]
  refine ⟨r,?_⟩
  by_contra! deny
  nlinarith [mul_pos (lt_of_le_of_ne p (Ne.symm deny.1))
    (sub_pos.mpr (lt_of_le_of_ne (q.trans bd) deny.2))]

lemma vertex {x y : ℝ} (h1 : -(1/2) ≤ x) (h2 : x ≤ 1/2)
    (h3 : -(1/2) ≤ y) (h4 : y ≤ 1/2) (h5 : -(1/2) ≤ x-y) (h6 : x-y ≤ 1/2)
    (hi : 1/4 ≤ x^2 + y^2 - x*y) :
    (x=1/2 ∧ (y=0 ∨ y=1/2)) ∨ (x= -(1/2) ∧ (y=0 ∨ y= -(1/2))) ∨
    (x=0 ∧ (y=1/2 ∨ y= -(1/2))) := by
  rcases le_total 0 x with px|nx <;> rcases le_total 0 y with py|ny
  · rcases le_total y x with h|h
    · exact Or.inl (sector py h h2 hi)
    · obtain ⟨e,j|j⟩ := sector px h h4 (by linarith)
      · exact Or.inr (Or.inr ⟨j,Or.inl e⟩)
      · exact Or.inl ⟨j,Or.inr e⟩
  · obtain ⟨e,j|j⟩ := sector px (show x ≤ x-y by linarith) h6 (by linarith)
    · exact Or.inr (Or.inr ⟨j,Or.inr (by linarith)⟩)
    · exact Or.inl ⟨j,Or.inl (by linarith)⟩
  · obtain ⟨e,j|j⟩ := sector py (show y ≤ y-x by linarith) (by linarith) (by linarith)
    · exact Or.inr (Or.inl ⟨by linarith,Or.inl j⟩)
    · exact Or.inr (Or.inr ⟨by linarith,Or.inl j⟩)
  · rcases le_total x y with h|h
    · obtain ⟨e,j|j⟩ := sector (neg_nonneg.mpr ny) (neg_le_neg h) (by linarith) (by linarith)
      · exact Or.inr (Or.inl ⟨by linarith,Or.inl (by linarith)⟩)
      · exact Or.inr (Or.inl ⟨by linarith,Or.inr (by linarith)⟩)
    · obtain ⟨e,j|j⟩ := sector (neg_nonneg.mpr nx) (neg_le_neg h) (by linarith) (by linarith)
      · exact Or.inr (Or.inr ⟨by linarith,Or.inr (by linarith)⟩)
      · exact Or.inr (Or.inl ⟨by linarith,Or.inr (by linarith)⟩)

lemma altitude (h : Cluster S D) (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D)
    (t : ⟪a,b⟫ = 1/2) (ac : apart a c) (bc : apart b c) (dc : apart (a-b) c)
    (deny : ¬Simplex D) :
    1/2 < (vol a b c)^2 := by
  have hd := close h ha hb t
  by_contra! bd
  have u := det3 a b c
  rw [dot_one h ha,dot_one h hb,dot_one h hc,t] at u
  have k := lower h hd hc dc.2
  have l := (pair h hd hc dc.1).1
  rw [inner_sub_left] at k l
  have v := vertex (lower h ha hc ac.2) (pair h ha hc ac.1).1
    (lower h hb hc bc.2) (pair h hb hc bc.1).1 k l (by linarith)
  apply deny
  have td : ⟪a,a-b⟫ = 1/2 := by rw [inner_sub_right,dot_one h ha,t];norm_num
  have db : ⟪b,a⟫ = 1/2 := by rw [real_inner_comm a b,t]
  have te : ⟪b,b-a⟫ = 1/2 := by rw [inner_sub_right,dot_one h hb,db];norm_num
  have he := close h hb ha db
  rcases v with ⟨e,j|j⟩ | ⟨e,j|j⟩ | ⟨e,j|j⟩
  · exact ⟨a,ha,a-b,hd,c,hc,td,e,by rw [inner_sub_left,e,j,sub_zero]⟩
  · exact ⟨a,ha,b,hb,c,hc,t,e,j⟩
  · exact ⟨a,ha,a-b,hd,-c,h.sym _ hc,td,by rw [inner_neg_right,e,neg_neg],
      by rw [inner_neg_right,inner_sub_left,e,j,sub_zero,neg_neg]⟩
  · exact ⟨a,ha,b,hb,-c,h.sym _ hc,t,by rw [inner_neg_right,e,neg_neg],
      by rw [inner_neg_right,j,neg_neg]⟩
  · exact ⟨b,hb,b-a,he,c,hc,te,j,by rw [inner_sub_left,e,j,sub_zero]⟩
  · exact ⟨b,hb,b-a,he,-c,h.sym _ hc,te,by rw [inner_neg_right,j,neg_neg],
      by rw [inner_neg_right,inner_sub_left,e,j,sub_zero,neg_neg]⟩
end Six
