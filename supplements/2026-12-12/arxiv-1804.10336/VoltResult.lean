import V_pos_inj
import V_distinct_ends
import V_counts
import V_left_inverse
import V_edge_compatible
namespace VoltSeven
open TwoPages OMA.S_arxiv_1804_10336
/-- Embeddability in one of the normalized 28-vertex covers recorded in note 1109634,
up to arbitrary relabeling of vertices and deletion of edges. -/
def Covered (G : SimpleGraph V) : Prop := ∃ t : T, valid t = true ∧ ∃ f : V ↪ V,
  ∀ e : DrawingEdge G, ∃ j : E, (f e.val.1,f e.val.2) = edge t j ∨
    (f e.val.1,f e.val.2) = (edge t j).swap

private theorem agree_map (f : V → V) {a b : V × V} (h : agrees a b) :
    agrees (f a.1,f a.2) (f b.1,f b.2) := by
  rcases h with rfl|rfl <;> simp [agrees]
private theorem agree_trans {a b c : V × V} (h1 : agrees a b) (h2 : agrees b c) :
    agrees a c := by rcases h1 with rfl|rfl <;> rcases h2 with rfl|rfl <;> simp [agrees]
private theorem symm_agree {a b : V × V} (h : agrees a b) : agrees b a := by
  rcases h with rfl|rfl <;> simp [agrees]

private theorem same_bounds (x : V → ℤ) {p q : V × V} (h : agrees p q) :
    (min (x q.1) (x q.2),max (x q.1) (x q.2)) =
    (min (x p.1) (x p.2),max (x p.1) (x p.2)) := by
  rcases h with rfl|rfl
  · rfl
  · exact Prod.ext (min_comm _ _) (max_comm _ _)

set_option maxHeartbeats 2000000 in
theorem draw_covered (G : SimpleGraph V) (covered : Covered G) : drawsWithAtMost G 11 := by
  classical
  obtain ⟨t,ok,f,hf⟩ := covered
  let r := base t
  let g : V ↪ V := f.trans ⟨sendV t,Function.LeftInverse.injective (left_inverse t ok)⟩
  let ord : V ↪ ℤ := g.trans ⟨xpos r,fun _ _ h => pos_inj _ _ _ h⟩
  have lab (e : DrawingEdge G) : ∃ j, agrees (g e.val.1,g e.val.2) (edge (repT r) j) := by
    obtain ⟨j,hj⟩ := hf e
    exact ⟨sendE t j, agree_trans (@agree_map (sendV t) (f e.val.1,f e.val.2) (edge t j) hj) (edge_compatible t ok j)⟩
  let ix : DrawingEdge G ↪ E := ⟨fun e => (lab e).choose, by
    intro e e' eq
    have h := (lab e).choose_spec
    change (lab e).choose = (lab e').choose at eq
    rw [eq] at h
    rcases agree_trans h (symm_agree (lab e').choose_spec) with s|s
    · exact Subtype.ext (Prod.ext (g.injective (congrArg Prod.fst s)) (g.injective (congrArg Prod.snd s)))
    · have h1 : e.val.1=e'.val.2 := g.injective (congrArg Prod.fst s)
      have h2 : e.val.2=e'.val.1 := g.injective (congrArg Prod.snd s)
      have he := e.property.1
      have hf' := e'.property.1
      omega⟩
  refine draw_book G ord ix (ends r) (side r) ?_ (distinct_ends r) (crossPairs r) (counts r) ?_
  · intro e
    exact same_bounds (xpos r) (lab e).choose_spec
  · intro i j lt sideEq alt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,sideEq,alt⟩

end VoltSeven
