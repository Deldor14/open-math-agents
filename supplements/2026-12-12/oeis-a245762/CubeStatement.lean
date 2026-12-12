import OMAStatements.S_oeis_a245762
import WitnessData
namespace CubeEightStatement
open OMA.S_oeis_a245762

/-- Adjacency in the authors' witness in coordinate i of a lower endpoint x
(bit i zero), in their original integer vertex labels. -/
def witnessEdge (x : Fin 256) (i : Fin 8) : Bool :=
  let p := 2 ^ i.val
  CubeEight.witnessBits.testBit (128*i.val + (x.val/(2*p))*p + x.val%p)

def stable : Prop := ∀ (H : SimpleGraph (Fin 8 → Bool)), H ≤ hypercube 8 → ¬ HasC4 H →
  ∀ a b : Fin 8, a < b →
    (∀ i : Fin 8, i=a ∨ i=b → ∀ x : Fin 256, x.val.testBit i.val=false →
      (H.Adj (fun k => x.val.testBit k.val) (fun k => (x.val + 2^i.val).testBit k.val)
       ↔ witnessEdge x i=true)) → H.edgeSet.ncard ≤ 682
end CubeEightStatement
