import OMAStatements.S_arxiv_2211_14909

namespace FixedPoly
open OMA.S_arxiv_2211_14909 SimpleGraph
abbrev Cell := ℤ × ℤ
abbrev Shape := Finset Cell

/-- Choose a leaf different from the root in a finite spanning tree. -/
theorem anchored_leaf {V : Type*} [Fintype V] [Nontrivial V] {G : SimpleGraph V}
    (h : G.Connected) (r : V) :
    ∃ a : V, a ≠ r ∧ (G.induce {a}ᶜ).Connected ∧ ∃ b, G.Adj a b := by
  classical
  obtain ⟨T,le,tr⟩ := h.exists_isTree_le
  obtain ⟨x,y,ne,cx,cy⟩ := tr.exists_ne_and_degree_eq_one
  have pick : ∃ a, a ≠ r ∧ T.degree a = 1 := by
    by_cases hr : x=r
    · exact ⟨y,hr ▸ ne.symm,cy⟩
    · exact ⟨x,hr,cx⟩
  obtain ⟨a,ar,da⟩ := pick
  exact ⟨a,ar,(tr.connected.induce_compl_singleton_of_degree_eq_one da).mono (by tauto),
    h.preconnected.exists_adj_of_nontrivial a⟩

theorem poly_erase {S : Shape} (h : IsPoly S) (big : 1 < S.card) :
    ∃ a ∈ S, a ≠ (0:Cell) ∧ IsPoly (S.erase a) ∧ ∃ b ∈ S.erase a, grid.Adj a b := by
  classical
  have : Nontrivial S := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using big)
  let r : S := ⟨0,h.1⟩
  obtain ⟨a,ar,conn,b,ab⟩ := anchored_leaf h.2.2 r
  have nz : a.val ≠ 0 := fun e => ar (Subtype.ext e)
  let f : ((grid.induce (S : Set Cell)).induce {a}ᶜ) →g
      grid.induce ((S.erase a.val : Shape) : Set Cell) :=
    { toFun := fun u => ⟨u.val.val, Finset.mem_erase.mpr
        ⟨fun eq => u.property (Subtype.ext eq),u.val.property⟩⟩
      map_rel' := fun p => p }
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp z.property
    exact ⟨⟨⟨z.val,mem⟩,fun eq => ne (congrArg Subtype.val eq)⟩,rfl⟩
  exact ⟨a.val,a.property,nz,⟨Finset.mem_erase.mpr ⟨nz.symm,h.1⟩,
    fun x hx => h.2.1 x (Finset.mem_of_mem_erase hx),conn.map f onto⟩,
    b.val,Finset.mem_erase.mpr ⟨fun e => ab.ne (Subtype.ext e.symm),b.property⟩,ab⟩

def good (c : Cell) : Prop := 0 < c.2 ∨ (c.2=0 ∧ 0 ≤ c.1)
instance (c : Cell) : Decidable (good c) := inferInstanceAs (Decidable (_ ∨ _))

theorem poly_insert {S : Shape} (h : IsPoly S) {a b : Cell}
    (ok : good a) (hb : b ∈ S) (ab : grid.Adj a b) : IsPoly (insert a S) := by
  classical
  refine ⟨Finset.mem_insert_of_mem h.1,?_,?_⟩
  · intro c hc
    rcases Finset.mem_insert.mp hc with rfl|hs
    exact ok
    exact h.2.1 _ hs
  · have one : (grid.induce ({a} : Set Cell)).Preconnected := by
      intro x y
      have eq : x=y := Subsingleton.elim _ _
      subst y
      exact Reachable.rfl
    have H := grid.connected_induce_union one h.2.2.preconnected (Set.mem_singleton a) hb ab
    have sets : ((insert a S : Shape) : Set Cell) = {a} ∪ (S : Set Cell) := by ext; simp
    rw [sets]
    exact H
end FixedPoly
