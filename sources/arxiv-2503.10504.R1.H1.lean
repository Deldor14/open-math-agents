import OMAReductions.R_arxiv_2503_10504_R1

/-!
Credit: @Deldor14. A finite specialization of the Andrásfai–Erdős–Sós
minimum-degree argument for odd girth. Use only the first eleven positions
on a shortest odd closed walk. Two positions sharing a neighbor must be
two or nine apart. No three distinct positions satisfy this pairwise.
-/
open SimpleGraph Finset

private theorem gaps {V : Type} {G : SimpleGraph V} {v z : V}
    (w : G.Walk v v) (odd : ¬ Even w.length) (long : 11 ≤ w.length)
    (minimal : ∀ x (u : G.Walk x x), u.length < w.length → Even u.length)
    (i j : Fin 11) (lt : i < j)
    (hi : G.Adj (w.getVert i.val) z) (hj : G.Adj (w.getVert j.val) z) :
    j.val = i.val + 2 ∨ j.val = i.val + 9 := by
  let p := ((w.take j.val).drop i.val).copy
    (by rw [Walk.take_getVert,inf_eq_right.mpr (show i.val ≤ j.val from lt.le)] :
      (w.take j.val).getVert i.val = w.getVert i.val) rfl
  have seg : p.length = j.val - i.val := by
    simp only [p,Walk.length_copy,Walk.drop_length,Walk.take_length,inf_eq_left.mpr
      (show j.val ≤ w.length by omega)]
  let short := p.append (.cons hj (.cons hi.symm .nil))
  let rest := (w.take i.val).append (.cons hi (.cons hj.symm (w.drop j.val)))
  have hs : short.length = j.val - i.val + 2 := by simp [short,seg]
  have hr : rest.length = i.val + (w.length - j.val + 2) := by
    simp [rest,Walk.take_length,Walk.drop_length,inf_eq_left.mpr
      (show i.val ≤ w.length by omega),Nat.add_assoc]
  have a := minimal _ short
  have b := minimal _ rest
  rw [hs,Nat.even_iff] at a
  rw [hr,Nat.even_iff] at b
  rw [Nat.even_iff] at odd
  omega

theorem OMA.solution : OMA.R_arxiv_2503_10504_R1.H1 := by
  classical
  intro V _ G size degree test
  apply two_colorable_iff_forall_loop_even.mpr
  by_contra! h
  obtain ⟨x,u,hu⟩ := h
  have ex : ∃ n : ℕ, ∃ (v : V) (w : G.Walk v v), w.length = n ∧ ¬ Even w.length :=
    ⟨u.length,x,u,rfl,hu⟩
  obtain ⟨v,w,hw,odd⟩ := Nat.find_spec ex
  have minimal : ∀ y (p : G.Walk y y), p.length < w.length → Even p.length := by
    intro y p lt
    by_contra hp
    exact (lt.trans_eq hw).not_ge (Nat.find_min' ex ⟨y,p,rfl,hp⟩)
  have long : 11 ≤ w.length := by
    have := mt (test v w) odd
    rw [Nat.even_iff] at odd
    omega
  let S := fun i : Fin 11 => G.neighborFinset (w.getVert i.val)
  have lower (i) : 4 ≤ (S i).card := by
    obtain ⟨f,inj,adj⟩ := degree (w.getVert i.val)
    have sub : univ.image f ⊆ S i := by
      intro z hz
      obtain ⟨j,_,rfl⟩ := mem_image.mp hz
      exact (mem_neighborFinset _ _ _).mpr (adj j)
    simpa [card_image_of_injective _ inj] using card_le_card sub
  have upper (z : V) : (univ.filter fun i => z ∈ S i).card ≤ 2 := by
    by_contra! big
    obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp big
    have gap (i j : Fin 11) (hi : i ∈ univ.filter fun k => z ∈ S k)
        (hj : j ∈ univ.filter fun k => z ∈ S k) (ne : i ≠ j) :
        i.val + 2 = j.val ∨ i.val + 9 = j.val ∨ j.val + 2 = i.val ∨ j.val + 9 = i.val := by
      have ei := (mem_neighborFinset _ _ _).mp (mem_filter.mp hi).2
      have ej := (mem_neighborFinset _ _ _).mp (mem_filter.mp hj).2
      rcases lt_or_gt_of_ne ne with lt | gt
      · have := gaps w odd long minimal i j lt ei ej
        omega
      · have := gaps w odd long minimal j i gt ej ei
        omega
    have e := gap a b ha hb ab
    have f := gap a c ha hc ac
    have g := gap b c hb hc bc
    omega
  have bound : 44 ≤ Fintype.card V * 2 := calc
    44 = ∑ _ : Fin 11, (4 : ℕ) := by simp
    _ ≤ ∑ i, (S i).card := sum_le_sum fun i _ => lower i
    _ = ∑ i, ∑ z : V, if z ∈ S i then 1 else 0 := by simp
    _ = ∑ z : V, (univ.filter fun i => z ∈ S i).card := by
      rw [sum_comm]
      simp [sum_boole]
    _ ≤ ∑ _ : V, 2 := sum_le_sum fun z _ => upper z
    _ = _ := by simp
  omega
