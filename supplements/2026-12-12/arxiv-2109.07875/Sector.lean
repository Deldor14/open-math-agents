import Exact
open private total rectangular contractible from OMAStatements.S_arxiv_2109_07875
namespace GridSeam
open SimpleGraph
def missed (m n : ℕ) := {E ∈ allSets m n | ∃ q, ¬hit E q}
def touchesAll (m n : ℕ) := {E ∈ cylSets m n | ∀ q, hit E q}
theorem missed_card (m n : ℕ) :
    (missed m n).ncard = (n+3)*rectangular m (n+3) := by
  let src := (Set.univ : Set (Fin (n+3))) ×ˢ rectSets m n
  let f (z : Fin (n+3) × Set (Sym2 (V m n))) := spun z.1 z.2
  have E : missed m n = f '' src := by
    ext E
    rw [Set.mem_image]
    change (E ∈ allSets m n ∧ ∃ q, ¬hit E q) ↔ _
    rw [cuttable]; constructor
    · rintro ⟨k,X,hX,eq⟩
      exact ⟨(k,X),⟨Set.mem_univ _,hX⟩,eq⟩
    · rintro ⟨⟨k,X⟩,h,eq⟩
      exact ⟨k,X,h.2,eq⟩
  have inj : Set.InjOn f src := fun a ha b hb eq =>
    Prod.ext (recover ha.2 hb.2 eq).1 (recover ha.2 hb.2 eq).2
  rw [E,inj.ncard_image]
  change ((Set.univ : Set (Fin (n+3))) ×ˢ rectSets m n).ncard = (n+3)*(rectSets m n).ncard
  simp only [Set.ncard_prod,Set.ncard_univ,Nat.card_fin]
/-- Exact error term in the seam injection. -/
theorem seam_decomposition (m n : ℕ) :
    contractible m (n+3) = (n+3)*rectangular m (n+3)+(touchesAll m n).ncard := by
  classical
  have partition : cylSets m n = missed m n ∪ touchesAll m n := by
    ext E; constructor
    · intro h
      by_cases good : ∀ q, hit E q
      · exact Or.inr ⟨h,good⟩
      · obtain ⟨x,w,hw,_,eq⟩ := h
        exact Or.inl ⟨⟨x,w,hw,eq⟩,Classical.not_forall.mp good⟩
    · rintro (h|h)
      · obtain ⟨k,F,hF,rfl⟩ := cuttable.mp h
        exact in_cylinder hF k
      · exact h.1
  have dis : Disjoint (missed m n) (touchesAll m n) := by
    rw [Set.disjoint_left]
    rintro E ⟨_,q,miss⟩ ⟨_,allhit⟩
    exact miss (allhit q)
  change (cylSets m n).ncard = _
  rw [partition,Set.ncard_union_eq dis,missed_card]
end GridSeam
