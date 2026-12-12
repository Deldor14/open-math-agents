import Stability
import General
open OMA.S_mo_314983 Filter Set
open scoped Topology
namespace OnePlane

def Preserves {ι} (p q : ι → Plane) : Prop :=
  ∀ i j k l, Disjoint (segment ℝ (p i) (p j)) (segment ℝ (p k) (p l)) →
    Disjoint (segment ℝ (q i) (q j)) (segment ℝ (q k) (q l))

private theorem contact {n : ℕ} {G : SimpleGraph (Fin n)} {p q : Fin n → Plane}
    (hp : IsOnePlaneDrawing G p) (hq : Regular q) (safe : Preserves p q)
    {i j k l : Fin n} (e : G.Adj i j) (f : G.Adj k l)
    (diff : s(k,l) ≠ s(i,j))
    (cross : (openSegment ℝ (q i) (q j) ∩ openSegment ℝ (q k) (q l)).Nonempty) :
    (openSegment ℝ (p i) (p j) ∩ openSegment ℝ (p k) (p l)).Nonempty := by
  obtain ⟨x,xe,xf⟩ := cross
  have avoid1 := (hp.2 s(i,j) e).1
  have avoid2 := (hp.2 s(k,l) f).1
  change Disjoint (openSegment ℝ (p i) (p j)) _ at avoid1
  change Disjoint (openSegment ℝ (p k) (p l)) _ at avoid2
  obtain ⟨ik,il,jk,jl⟩ := hq.apart e.ne f.ne diff xe xf
  have hit : ¬ Disjoint (segment ℝ (p i) (p j)) (segment ℝ (p k) (p l)) :=
    fun h => Set.disjoint_left.mp (safe _ _ _ _ h) (openSegment_subset_segment _ _ _ xe)
      (openSegment_subset_segment _ _ _ xf)
  rw [Set.not_disjoint_iff] at hit
  obtain ⟨y,ye,yf⟩ := hit
  rw [←insert_endpoints_openSegment, Set.mem_insert_iff, Set.mem_insert_iff] at ye yf
  rcases ye with a|b|c
  · subst y
    rcases yf with u|v|w
    · exact (ik (hp.1 u)).elim
    · exact (il (hp.1 v)).elim
    · exact (Set.disjoint_left.mp avoid2 w ⟨i,rfl⟩).elim
  · subst y
    rcases yf with u|v|w
    · exact (jk (hp.1 u)).elim
    · exact (jl (hp.1 v)).elim
    · exact (Set.disjoint_left.mp avoid2 w ⟨j,rfl⟩).elim
  · rcases yf with u|v|w
    · subst y; exact (Set.disjoint_left.mp avoid1 c ⟨k,rfl⟩).elim
    · subst y; exact (Set.disjoint_left.mp avoid1 c ⟨l,rfl⟩).elim
    · exact ⟨y,c,w⟩

theorem transfer {n : ℕ} {G : SimpleGraph (Fin n)} {p q : Fin n → Plane}
    (hp : IsOnePlaneDrawing G p) (hq : Regular q) (safe : Preserves p q) :
    IsOnePlaneDrawing G q := by
  refine ⟨hq.injective,?_⟩
  intro e
  induction e using Sym2.ind with
  | _ i j =>
    intro he
    have adj : G.Adj i j := he
    constructor
    · rw [Set.disjoint_left]
      rintro _ hx ⟨v,rfl⟩
      exact hq.off adj.ne v hx
    · apply le_trans (Set.ncard_le_ncard (t:={f ∈ G.edgeSet | f ≠ s(i,j) ∧
          (edgeInterior p s(i,j) ∩ edgeInterior p f).Nonempty}) ?_) (hp.2 _ he).2
      intro f
      induction f using Sym2.ind with
      | _ k l =>
        rintro ⟨hf,ne,cross⟩
        exact ⟨hf,ne,contact hp hq safe adj (show G.Adj k l from hf) ne cross⟩
end OnePlane
