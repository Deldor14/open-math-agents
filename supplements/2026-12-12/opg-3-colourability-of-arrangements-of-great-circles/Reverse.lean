import Converse
open OMA.S_opg_3_colourability_of_arrangements_of_great_circles
open OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2
open scoped Matrix
namespace SignedCircles

theorem reverse_colouring : (type_of% @OMA.S_opg_3_colourability_of_arrangements_of_great_circles.main) → H3 := by
  intro solve k z hk gen
  obtain ⟨n,p,hlin,hp⟩ := labels z hk gen
  obtain ⟨c,hc⟩ := solve k n hk hlin
  refine ⟨fun i j => c (p i j),?_⟩
  rintro i j a b hij hab diff ⟨m,hm,hm'⟩ signs
  obtain ⟨hi,hj,hs⟩ := hp i j hij
  obtain ⟨ha,hb,ht⟩ := hp a b hab
  have pm : OnCircle (n m) (p i j) := by
    rcases hm with e|e
    · exact e ▸ hi
    · exact e ▸ hj
  have qm : OnCircle (n m) (p a b) := by
    rcases hm' with e|e
    · exact e ▸ ha
    · exact e ▸ hb
  have neq : ¬ (p a b = p i j ∨ p a b = -p i j) := by
    intro eq
    have supp : ∀ l, OnCircle (n l) (p a b) → i = l ∨ j = l := by
      intro l h
      have h' : OnCircle (n l) (p i j) := by
        refine ⟨hi.1,?_⟩
        have h0 := h.2
        rcases eq with e|e
        · rwa [e] at h0
        rw [e,inner_neg_right,neg_eq_zero] at h0
        exact h0
      by_contra! hne
      exact no_three_circles hlin hij hne.1 hne.2 hi hj h'
    have rev : i = b ∧ j = a := by
      have := supp a ha
      have := supp b hb
      grind
    obtain ⟨l,hil,hjl⟩ := exists_third_index hk i j
    have pos := signs l hil hjl (rev.2 ▸ hjl) (rev.1 ▸ hil)
    rw [← rev.1,← rev.2, ← cross_anticomm (z i) (z j), dotProduct_neg, mul_neg] at pos
    exact (not_lt.mpr (neg_nonpos.mpr (mul_self_nonneg _))) pos
  apply hc _ _ ⟨i,j,hij,hi,hj⟩ ⟨a,b,hab,ha,hb⟩
  refine arc_of_signs hk hlin (fun e => neq (.inl e.symm)) (fun e => neq (.inr e)) pm qm ?_
  intro l
  by_cases hil : i = l
  · rw [← hil,hi.2,zero_mul]
  by_cases hjl : j = l
  · rw [← hjl,hj.2,zero_mul]
  by_cases hal : a = l
  · rw [← hal,ha.2,mul_zero]
  by_cases hbl : b = l
  · rw [← hbl,hb.2,mul_zero]
  have zpos : 0 < ((z l ⬝ᵥ (z i ⨯₃ z j) : ℤ) : ℝ) * ((z l ⬝ᵥ (z a ⨯₃ z b) : ℤ) : ℝ) := by
    exact_mod_cast signs l hil hjl hal hbl
  have h := ht l hal hbl
  rw [mul_comm] at h
  exact (signs_trans (hs l hil hjl) (signs_trans zpos h)).le

end SignedCircles
