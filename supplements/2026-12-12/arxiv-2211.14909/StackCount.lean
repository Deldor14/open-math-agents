import Stack
namespace FixedPoly
open OMA.S_arxiv_2211_14909

private theorem left_subset {s s' t t' : Shape} {d d' : ℤ} (h : IsPoly t')
    (eq : join s t d = join s' t' d') (he : height s ≤ height s') : s ⊆ s' := by
  intro p ps
  have inJ : p ∈ join s t d := Finset.mem_union_left _ ps
  rw [eq] at inJ
  exact (Finset.mem_union.mp inJ).resolve_right (fun hu =>
    (not_lt_of_ge ((le_height ps).trans he)) (upper_above h hu))

private theorem offset_le {s t t' : Shape} {d d' : ℤ} (h : IsPoly t) (h' : IsPoly t')
    (e : upper s t d = upper s t' d') : d' ≤ d := by
  have mem : shift d (height s+1) 0 ∈ upper s t d := Finset.mem_image_of_mem _ h.1
  obtain ⟨b,hb,eq⟩ := Finset.mem_image.mp (e ▸ mem : shift d (height s+1) 0 ∈ upper s t' d')
  have x := congrArg Prod.fst eq
  have y := congrArg Prod.snd eq
  change d'+b.1=d+0 at x
  change height s+1+b.2=height s+1+0 at y
  have ok := h'.2.1 b hb
  omega

theorem join_inj {s s' t t' : Shape} {d d' : ℤ} (h : IsPoly t) (h' : IsPoly t')
    (eq : join s t d = join s' t' d') (card : s.card=s'.card) :
    s=s' ∧ t=t' ∧ d=d' := by
  have same : s=s' := by
    rcases le_total (height s) (height s') with le|le
    · exact Finset.eq_of_subset_of_card_le (left_subset h' eq le) card.ge
    · exact (Finset.eq_of_subset_of_card_le (left_subset h eq.symm le) card.le).symm
  subst s'
  have ueq : upper s t d = upper s t' d' := by
    ext p
    have H := Finset.ext_iff.mp eq p
    change p ∈ s ∪ upper s t d ↔ p ∈ s ∪ upper s t' d' at H
    rcases Classical.em (p ∈ s) with ps|ps
    · exact iff_of_false (Finset.disjoint_left.mp (join_disjoint h) ps)
          (Finset.disjoint_left.mp (join_disjoint h') ps)
    · simpa [ps] using H
  have deq := le_antisymm (offset_le h' h ueq.symm) (offset_le h h' ueq)
  subst d'
  exact ⟨rfl,Finset.image_inj (shift_inj ..) |>.mp ueq,rfl⟩

/-- Count every possible integer horizontal displacement joining two fixed
polyominoes across a horizontal line. A split of prescribed area is unique. -/
theorem weighted_stacking (n m : ℕ) :
    ∑ S ∈ layer n, ∑ T ∈ layer m, (offsets S T).card ≤ P (n+m+2) := by
  classical
  let choices := (layer n).sigma (fun s => (layer m).sigma (fun t => offsets s t))
  let draw := fun p : (s : Shape) × (t : Shape) × ℤ => join p.1 p.2.1 p.2.2
  have inj : Set.InjOn draw (choices : Set _) := by
    rintro ⟨s,t,d⟩ ha ⟨s',t',d'⟩ hb eq
    obtain ⟨hs,ht⟩ := Finset.mem_sigma.mp ha
    obtain ⟨hs',ht'⟩ := Finset.mem_sigma.mp hb
    obtain ⟨ht,_⟩ := Finset.mem_sigma.mp ht
    obtain ⟨ht',_⟩ := Finset.mem_sigma.mp ht'
    obtain ⟨rfl,rfl,rfl⟩ := join_inj ((mem_layer ..).mp ht).2 ((mem_layer ..).mp ht').2 eq
      (((mem_layer ..).mp hs).1.trans ((mem_layer ..).mp hs').1.symm)
    rfl
  have inc : choices.image draw ⊆ layer (n+m+1) := by
    intro z hz
    obtain ⟨⟨s,t,d⟩,hp,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hs,ht⟩ := Finset.mem_sigma.mp hp
    obtain ⟨ht,hd⟩ := Finset.mem_sigma.mp ht
    obtain ⟨cs,ps⟩ := (mem_layer ..).mp hs
    obtain ⟨ct,pt⟩ := (mem_layer ..).mp ht
    apply (mem_layer ..).mpr
    exact ⟨by change (join s t d).card=_; rw [join_size d pt,cs,ct]; omega,join_poly ps pt hd⟩
  have H := Finset.card_le_card inc
  rw [Finset.card_image_of_injOn inj] at H
  simpa only [choices,Finset.card_sigma,number] using H
end FixedPoly
