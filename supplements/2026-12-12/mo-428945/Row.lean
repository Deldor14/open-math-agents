import Rim
open OMA.S_mo_428945 Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Six
open Classical
variable {S D : Finset Space} {a b c x y w : Space}


lemma cooccur (h : Cluster S D) (ha : a ∈ D)
    (t : top S w (rad a) x) (hb : b ∈ D) (wb : ⟪w,b⟫ < 0)
    (hc : c ∈ D) (wc : ⟪w,c⟫ < 0) (bc : b ≠ c) :
    x+b ∈ S ∨ x+c ∈ S := by
  by_contra! no
  let U := moves S D x
  have sm : (both U).card ≤ 2 := by
    refine (card_le_card (rim_both h ha t)).trans ?_
    exact (card_insert_le _ _).trans (by simp)
  have miss : ∀ v, ⟪w,v⟫ < 0 → x+v ∉ S → v ∉ spread U ∧ -v ∉ spread U := by
    intro v hv hn
    have e : v ∉ U := fun p => hn (mem_move.mp p).2
    have f : -v ∉ U := by
      intro p
      have l := down t p
      rw [inner_neg_right] at l
      linarith
    simp [mem_spread,e,f]
  obtain ⟨nb,nmb⟩ := miss _ wb no.1
  obtain ⟨nc,_⟩ := miss _ wc no.2
  have e : -b ≠ c := by
    intro eq
    rw [←eq,inner_neg_right] at wc
    linarith
  have sub : insert b (insert (-b) (insert c (spread U))) ⊆ D :=
    insert_subset hb (insert_subset (h.sym _ hb) (insert_subset hc (spread_sub h)))
  have l := (card_le_card sub).trans h.few
  rw [card_insert_of_notMem (by simp [diff_neg h hb,bc,nb]),
      card_insert_of_notMem (by simp [e,nmb]),card_insert_of_notMem nc] at l
  have k : 12 ≤ (spread U).card + (both U).card := budget h t.1
  omega

lemma along (h : Cluster S D) (ha : a ∈ D) (wa : ⟪w,a⟫ = 0)
    (hb : b ∈ D) (wb : ⟪w,b⟫ < 0) (hc : c ∈ D) (wc : ⟪w,c⟫ < 0) (bc : b ≠ c) :
    ∃ x, x+b ∈ S ∧ x+a+c ∈ S := by
  let T := S.filter (top S w (rad a))
  have ne : T.Nonempty := by
    obtain ⟨x,t⟩ := summit h w (rad a)
    exact ⟨x,mem_filter.mpr ⟨t.1,t⟩⟩
  obtain ⟨z,hz,lo⟩ := T.exists_min_image (fun x => ⟪a,x⟫) ne
  have t := (mem_filter.mp hz).2
  have first := (full h t.1 (by
    intro v hv
    have k := rim_both h ha t hv
    simp only [mem_insert,mem_singleton] at k
    have hm : z + -a ∈ S := by
      rcases k with rfl|e
      · exact (mem_move.mp (mem_both.mp hv).2).2
      · rw [←e];exact (mem_move.mp (mem_both.mp hv).1).2
    have tm : top S w (rad (-a)) z := by simpa [top,rad,inner_neg_left] using t
    have s := shift h (h.sym _ ha) (by rw [inner_neg_right,wa,neg_zero]) tm hm
    have l := lo _ (mem_filter.mpr ⟨hm,by simpa [top,rad,inner_neg_left] using s⟩)
    rw [inner_add_right,inner_neg_right,dot_one h ha] at l
    linarith)).1
  have mb : b ∈ spread (moves S D z) := by rw [first];exact hb
  have zb : z+b ∈ S := by
    rcases mem_spread.mp mb with p|m
    · exact (mem_move.mp p).2
    · have l := down t m
      rw [inner_neg_right] at l
      linarith
  have za : z+a ∈ S := by
    have m : a ∈ spread (moves S D z) := by rw [first];exact ha
    rcases mem_spread.mp m with p|m
    · exact (mem_move.mp p).2
    · have hm := (mem_move.mp m).2
      have tm : top S w (rad (-a)) z := by simpa [top,rad,inner_neg_left] using t
      have s := shift h (h.sym _ ha) (by rw [inner_neg_right,wa,neg_zero]) tm hm
      have l := lo _ (mem_filter.mpr ⟨hm,by simpa [top,rad,inner_neg_left] using s⟩)
      rw [inner_add_right,inner_neg_right,dot_one h ha] at l
      linarith
  obtain ⟨p,hp,hi⟩ := (T.filter fun x => x+b ∈ S ∧ x+a ∈ S).exists_max_image
    (fun x => ⟪a,x⟫) ⟨z,mem_filter.mpr ⟨hz,zb,za⟩⟩
  obtain ⟨pt,pb,pa⟩ := mem_filter.mp hp
  have s := shift h ha wa (mem_filter.mp pt).2 pa
  refine ⟨p,pb,?_⟩
  by_contra fail
  have nb := (cooccur h ha s hb wb hc wc bc).resolve_right fail
  have na := forces h ha s hc wc fail
  have l := hi _ (mem_filter.mpr ⟨mem_filter.mpr ⟨pa,s⟩,nb,na⟩)
  rw [inner_add_right,dot_one h ha] at l
  linarith
end Six
