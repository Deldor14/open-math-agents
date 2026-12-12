import Layers
namespace FixedPoly
open OMA.S_arxiv_2211_14909

def height (s : Shape) : ℤ := if h : s.Nonempty then s.sup' h Prod.snd else 0
theorem le_height {s : Shape} {p : Cell} (hp : p ∈ s) : p.2 ≤ height s := by
  rw [height,dif_pos ⟨p,hp⟩]
  exact Finset.le_sup' Prod.snd hp

def shift (x y : ℤ) (p : Cell) : Cell := (x+p.1,y+p.2)
theorem shift_inj (x y : ℤ) : Function.Injective (shift x y) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  simpa [shift] using h

theorem shift_adj (x y : ℤ) {a b : Cell} (adj : grid.Adj a b) :
    grid.Adj (shift x y a) (shift x y b) := by
  rcases a with ⟨u,v⟩
  rcases b with ⟨c,d⟩
  simpa [grid,SimpleGraph.fromRel_adj,shift] using adj

def offsets (s t : Shape) : Finset ℤ :=
  ((s.filter (fun a => a.2=height s)) ×ˢ (t.filter (fun b => b.2=0))).image (fun ab => ab.1.1-ab.2.1)

def upper (s t : Shape) (d : ℤ) := t.image (shift d (height s+1))
def join (s t : Shape) (d : ℤ) := s ∪ upper s t d

theorem pos_height {s : Shape} (h : IsPoly s) : 0 ≤ height s :=
  le_height (show (0:Cell) ∈ s from h.1)

theorem upper_above {s t : Shape} {d : ℤ} {p : Cell} (h : IsPoly t) (hp : p ∈ upper s t d) :
    height s < p.2 := by
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hp
  have H := h.2.1 b hb
  change _ < height s+1+b.2
  omega

theorem join_disjoint {s t : Shape} {d : ℤ} (h : IsPoly t) : Disjoint s (upper s t d) :=
  Finset.disjoint_left.mpr fun _ hs ht => (not_lt_of_ge (le_height hs)) (upper_above h ht)

theorem join_size {s t : Shape} (d : ℤ) (h : IsPoly t) :
    (join s t d).card = s.card+t.card := by
  rw [join,Finset.card_union_of_disjoint (join_disjoint h),upper,Finset.card_image_of_injective _ (shift_inj ..)]

theorem join_poly {s t : Shape} {d : ℤ} (hs : IsPoly s) (ht : IsPoly t) (hd : d ∈ offsets s t) :
    IsPoly (join s t d) := by
  classical
  refine ⟨Finset.mem_union_left _ hs.1,?_,?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with h|h
    · exact hs.2.1 _ h
    · exact Or.inl (lt_of_le_of_lt (pos_height hs) (upper_above ht h))
  · let f : (grid.induce (t : Set Cell)) →g (grid.induce (upper s t d : Set Cell)) :=
      { toFun := fun p => ⟨shift d (height s+1) p.val,Finset.mem_image_of_mem _ p.property⟩
        map_rel' := fun rel => shift_adj _ _ rel }
    have onto : Function.Surjective f := by
      intro p
      obtain ⟨b,hb,e⟩ := Finset.mem_image.mp p.property
      exact ⟨⟨b,hb⟩,Subtype.ext e⟩
    obtain ⟨⟨a,b⟩,hab,e⟩ := Finset.mem_image.mp hd
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp hab
    obtain ⟨as',ay⟩ := Finset.mem_filter.mp ha
    obtain ⟨bt,by'⟩ := Finset.mem_filter.mp hb
    change a.2=height s at ay
    change b.2=0 at by'
    change a.1-b.1=d at e
    have link : grid.Adj a (shift d (height s+1) b) := by
      apply mem_neighbors.mp
      unfold neighbors
      simp only [Finset.mem_insert,Finset.mem_singleton,shift,Prod.ext_iff] 
      omega
    have con := grid.connected_induce_union hs.2.2.preconnected
      (ht.2.2.map f onto).preconnected as' (Finset.mem_image_of_mem _ bt) link
    rwa [join,Finset.coe_union]
end FixedPoly
