import Cut
import OMAStatements.S_arxiv_2109_07875
open private rectangle cylinder GridVertex cycleCount winding total rectangular contractible noncontractible from OMAStatements.S_arxiv_2109_07875
namespace GridSeam
open SimpleGraph
def rectSets (m n : ℕ) : Set (Set (Sym2 (V m n))) :=
 {E | ∃ (x : V m n) (w : (R m n).Walk x x), w.IsHamiltonianCycle ∧ True ∧ w.edgeSet = E}
def cylSets (m n : ℕ) : Set (Set (Sym2 (V m n))) :=
 {E | ∃ (x : V m n) (w : (C m n).Walk x x), w.IsHamiltonianCycle ∧
   (w.darts.map (fun d => jump d.fst d.snd)).sum = 0 ∧ w.edgeSet = E}
theorem in_cylinder {m n} {E : Set (Sym2 (V m n))} (h : E ∈ rectSets m n) (k : Fin (n+3)) :
    spun k E ∈ cylSets m n := by
  obtain ⟨x,w,hw,_,rfl⟩ := h
  refine ⟨_,w.map (roll k),hw.map (roll_bij k),?_,?_⟩
  · rw [jump_sum,sub_self]
  · exact w.edgeSet_map _
theorem recover {m n} {E F : Set (Sym2 (V m n))} (he : E ∈ rectSets m n)
    (hf : F ∈ rectSets m n) {k l : Fin (n+3)} (eq : spun k E=spun l F) : k=l ∧ E=F := by
  obtain ⟨x,w,hw,_,rfl⟩ := he
  obtain ⟨y,z,hz,_,rfl⟩ := hf
  let top : Fin (n+3) := ⟨n+2,by omega⟩
  have no : ¬hit (spun k w.edgeSet) (top+k) := by
    rw [hit_spun,hit_iff w hw]; change ¬n+2+1<n+3; omega
  have kl : k=l := by
    by_contra ne
    let j := top+k-l
    have jend : j+l=top+k := sub_add_cancel _ _
    have different : j≠top := by
      intro h; rw [h] at jend
      exact ne (add_left_cancel jend).symm
    have below : j.val+1<n+3 := by
      have hh : j.val≠n+2 := fun h => different (Fin.ext h)
      omega
    have yes := (hit_spun z.edgeSet j l).mpr ((hit_iff z hz j).mpr below)
    rw [jend,←eq] at yes
    exact no yes
  subst l
  exact ⟨rfl,(Set.image_injective.mpr (rot k).toEmbedding.sym2Map.injective) eq⟩
/-- Each rectangular Hamiltonian edge set produces one distinct zero-winding edge set
for each possible missing seam of the cylinder. -/
theorem seam_lower (m n : ℕ) :
    (n+3)*rectangular m (n+3) ≤ contractible m (n+3) := by
  classical
  let source := (Set.univ : Set (Fin (n+3))) ×ˢ rectSets m n
  let f (z : Fin (n+3) × Set (Sym2 (V m n))) := spun z.1 z.2
  have result := Set.ncard_le_ncard_of_injOn (s:=source) (t:=cylSets m n) f
    (fun z hz => in_cylinder hz.2 z.1)
    (fun a ha b hb eq => Prod.ext (recover ha.2 hb.2 eq).1 (recover ha.2 hb.2 eq).2)
  change (n+3)*(rectSets m n).ncard ≤ (cylSets m n).ncard
  simpa only [source,Set.ncard_prod,Set.ncard_univ,Nat.card_fin] using result
end GridSeam
