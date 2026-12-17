import OMAReductions.R_oeis_a304525_R1

open Finset

set_option maxHeartbeats 800000 in
theorem OMA.solution : OMA.R_oeis_a304525_R1.H2 := by
  classical
  intro X _ _ F d separate sparse
  let supp (t : (X × X) × (X × X)) : Finset X := {t.1.1,t.1.2,t.2.1,t.2.2}
  let localF (S : Finset X) := F.filter (fun t => supp t ⊆ S)
  have bound (S) : (localF S).card ≤ d * S.card := by
    refine le_trans (card_le_card ?_) (sparse S)
    intro t ht
    obtain ⟨hf,hs⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hf,hs (by simp [supp]),hs (by simp [supp]),
      hs (by simp [supp]),hs (by simp [supp])⟩
  have light (S : Finset X) (hne : S.Nonempty) :
      ∃ x ∈ S, ((localF S).filter (fun t => x ∈ supp t)).card ≤ 4 * d := by
    by_contra h
    have big (x) (hx : x ∈ S) :
        4 * d < ((localF S).filter (fun t => x ∈ supp t)).card :=
      lt_of_not_ge (fun e => h ⟨x,hx,e⟩)
    have hsum := sum_lt_sum_of_nonempty hne big
    simp only [card_filter] at hsum
    rw [sum_comm] at hsum
    have small (t) (_ : t ∈ localF S) :
        (∑ x ∈ S, if x ∈ supp t then 1 else 0 : ℕ) ≤ 4 := by
      rw [← card_filter]
      refine le_trans (card_le_card (t := supp t) (fun x hx => (mem_filter.mp hx).2)) ?_
      unfold supp
      exact le_trans (card_insert_le _ _) (Nat.add_le_add_right
        (le_trans (card_insert_le _ _) (Nat.add_le_add_right card_le_two 1)) 1)
    have hh := lt_of_lt_of_le hsum (sum_le_sum small)
    simp only [sum_const, smul_eq_mul] at hh
    apply (not_le_of_gt hh)
    calc
      _ ≤ d * S.card * 4 := Nat.mul_le_mul_right _ (bound S)
      _ = S.card * (4 * d) := by ac_rfl
  suffices cover : ∀ S : Finset X, ∃ f : X → Fin (4 * d + 1), ∀ t ∈ localF S,
      f t.1.1 ≠ f t.1.2 ∨ f t.2.1 ≠ f t.2.2 by
    obtain ⟨f,h⟩ := cover univ
    exact ⟨f,fun t ht => h t (mem_filter.mpr ⟨ht,subset_univ _⟩)⟩
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hne : S.Nonempty
    · obtain ⟨x,hx,hsmall⟩ := light S hne
      obtain ⟨g,hg⟩ := ih (S.erase x) (erase_ssubset hx)
      let hit := (localF S).filter (fun t => x ∈ supp t)
      let mate (t : (X × X) × (X × X)) :=
        if t.1.1 = x then t.1.2 else if t.1.2 = x then t.1.1 else
        if t.2.1 = x then t.2.2 else t.2.1
      have few : (hit.image (fun t => g (mate t))).card <
          (univ : Finset (Fin (4*d+1))).card := by
        rw [card_univ,Fintype.card_fin]
        exact Nat.lt_succ_of_le (le_trans card_image_le hsmall)
      obtain ⟨b,_,hb⟩ := exists_mem_notMem_of_card_lt_card few
      let f (z) := if z = x then b else g z
      refine ⟨f,fun t ht => ?_⟩
      obtain ⟨htF,hs⟩ := mem_filter.mp ht
      obtain ⟨n₁,n₂⟩ := separate t htF
      by_cases yes : x ∈ supp t
      · have diff : g (mate t) ≠ b :=
          fun eq => hb (mem_image.mpr ⟨t,mem_filter.mpr ⟨ht,yes⟩,eq⟩)
        by_cases ha : t.1.1 = x
        · left
          have ha' : t.1.2 ≠ x := fun e => n₁ (ha.trans e.symm)
          simpa [f,mate,ha,ha'] using diff.symm
        by_cases hb' : t.1.2 = x
        · left
          simpa [f,mate,ha,hb'] using diff
        by_cases hc : t.2.1 = x
        · right
          have hc' : t.2.2 ≠ x := fun e => n₂ (hc.trans e.symm)
          simpa [f,mate,ha,hb',hc,hc'] using diff.symm
        have hd : t.2.2 = x := by
          simp only [supp,mem_insert,mem_singleton] at yes
          rcases yes with h|h|h|h
          · exact (ha h.symm).elim
          · exact (hb' h.symm).elim
          · exact (hc h.symm).elim
          · exact h.symm
        right
        simpa [f,mate,ha,hb',hc,hd] using diff
      · have hnot (z) (hz : z ∈ supp t) : z ≠ x := by
          intro e
          exact yes (e ▸ hz)
        have hsub : supp t ⊆ S.erase x :=
          fun z hz => mem_erase.mpr ⟨hnot z hz,hs hz⟩
        have eq (z) (hz : z ∈ supp t) : f z = g z := if_neg (hnot z hz)
        rw [eq _ (by simp [supp]),eq t.1.2 (by simp [supp]),
          eq t.2.1 (by simp [supp]),eq t.2.2 (by simp [supp])]
        exact hg t (mem_filter.mpr ⟨htF,hsub⟩)
    · refine ⟨fun _ => 0,fun t ht => ?_⟩
      exact (hne ⟨t.1.1,(mem_filter.mp ht).2 (by simp [supp])⟩).elim
