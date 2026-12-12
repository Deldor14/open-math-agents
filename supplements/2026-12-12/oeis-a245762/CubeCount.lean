import Ledger
import CubeGeometry
import CubeStatement
namespace CubeEight
open OMA.S_oeis_a245762
theorem graph_count {G : SimpleGraph Vertex} (sub : G ≤ hypercube 8) :
    G.edgeSet.ncard ≤ count (selected G) := by
  classical
  calc G.edgeSet.ncard ≤ (pair '' {e | selected G e = true}).ncard := Set.ncard_le_ncard (graph_covered sub)
       _ ≤ {e : E | selected G e=true}.ncard := Set.ncard_image_le
       _ = count (selected G) := by
         have hs : {e : E | selected G e=true} = ↑(Finset.univ.filter (fun e => selected G e=true)) := by ext; simp
         rw [hs,Set.ncard_coe_finset]
         rw [Finset.card_filter]
         unfold count
         apply Finset.sum_congr rfl
         intro e _
         cases H : selected G e <;> simp

set_option maxRecDepth 8192 in
theorem countWitness : count witness=682 := by
  rw [count,← List.toFinset_finRange 1024,List.sum_toFinset _ (List.nodup_finRange _)]
  decide +kernel

set_option maxRecDepth 8192 in
theorem labelOK : ∀ e : E, (base e).testBit (axis e)=false ∧
    flip (base e) (axis e) = base e + 2^axis e ∧
    128*axis e + (base e/(2*2^axis e))*2^axis e + base e%2^axis e = e.val ∧ base e < 256 := by
  decide +kernel

def maskOf (a b : Dir) := 255-2^a.val-2^b.val
theorem maskOK : ∀ a b k : Dir, a < b →
    ((maskOf a b).testBit k.val = false ↔ k=a ∨ k=b) := by decide +kernel

theorem agrees_of_graph {G : SimpleGraph Vertex} {a b : Dir} (lt : a<b)
    (h : ∀ i : Fin 8, i=a ∨ i=b → ∀ x : Fin 256, x.val.testBit i.val=false →
      (G.Adj (fun k => x.val.testBit k.val) (fun k => (x.val + 2^i.val).testBit k.val)
       ↔ CubeEightStatement.witnessEdge x i=true)) : Agrees (maskOf a b) (selected G) := by
  intro e fixed
  let i : Dir := ⟨axis e,by unfold axis; omega⟩
  have axes := (maskOK a b i lt).mp fixed
  obtain ⟨lo,hi,label,bound⟩ := labelOK e
  have eq := h i axes ⟨base e,bound⟩ lo
  change G.Adj (word (base e)) (word (base e + 2^axis e)) ↔ witnessBits.testBit _ = true at eq
  rw [← hi,label] at eq
  exact Bool.eq_iff_iff.mpr ((selected_iff ..).trans eq)

end CubeEight
