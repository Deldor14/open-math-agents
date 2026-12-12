import Erase
namespace FixedPoly
open OMA.S_arxiv_2211_14909

def neighbors (a : Cell) : Finset Cell :=
  {(a.1+1,a.2), (a.1-1,a.2), (a.1,a.2+1), (a.1,a.2-1)}

theorem mem_neighbors {a b : Cell} : a ∈ neighbors b ↔ grid.Adj a b := by
  rcases a with ⟨x,y⟩
  rcases b with ⟨u,v⟩
  simp only [neighbors,Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,grid,
    SimpleGraph.fromRel_adj,ne_eq]
  omega

def frontier (s : Shape) : Finset Cell :=
  (s.biUnion neighbors).filter (fun a => good a ∧ a ∉ s)

theorem mem_frontier {a : Cell} {s : Shape} : a ∈ frontier s ↔
    (∃ b ∈ s, grid.Adj a b) ∧ good a ∧ a ∉ s := by
  simp [frontier,mem_neighbors]

def children (s : Shape) : Finset Shape := (frontier s).image (fun a => insert a s)
def layer : ℕ → Finset Shape
  | 0 => {{0}}
  | n+1 => (layer n).biUnion children

theorem mem_layer (n : ℕ) (s : Shape) :
    s ∈ layer n ↔ s.card=n+1 ∧ IsPoly s := by
  induction n generalizing s with
  | zero =>
    have root : IsPoly ({0} : Shape) := by
      refine ⟨by simp,?_,?_⟩
      · simp
      · rw [Finset.coe_singleton]
        exact SimpleGraph.Connected.of_subsingleton
    simp only [layer,Finset.mem_singleton,zero_add]
    constructor
    · rintro rfl; exact ⟨by simp,root⟩
    · rintro ⟨card,poly⟩
      obtain ⟨a,rfl⟩ := Finset.card_eq_one.mp card
      have := Finset.mem_singleton.mp poly.1
      subst a
      rfl
  | succ n ih =>
    simp only [layer,Finset.mem_biUnion,children,Finset.mem_image,mem_frontier]
    constructor
    · rintro ⟨t,ht,a,⟨⟨b,hb,ab⟩,ok,fresh⟩,rfl⟩
      obtain ⟨card,poly⟩ := (ih t).mp ht
      exact ⟨by rw [Finset.card_insert_of_notMem fresh,card],poly_insert poly ok hb ab⟩
    · rintro ⟨card,poly⟩
      obtain ⟨a,ha,_,hp,b,hb,ab⟩ := poly_erase poly (by omega)
      exact ⟨s.erase a,(ih _).mpr ⟨by rw [Finset.card_erase_of_mem ha,card]; omega,hp⟩,
        a,⟨⟨b,hb,ab⟩,poly.2.1 a ha,Finset.notMem_erase _ _⟩,Finset.insert_erase ha⟩

theorem number (n : ℕ) : P (n+1) = (layer n).card := by
  let e : {s : Shape // s.card=n+1 ∧ IsPoly s} ≃ ↥(layer n) :=
    Equiv.subtypeEquivRight (fun s => (mem_layer n s).symm)
  exact (Nat.card_congr e).trans (Nat.card_eq_fintype_card.trans (Fintype.card_coe _))
end FixedPoly
