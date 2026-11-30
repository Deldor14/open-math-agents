import Mathlib.Tactic

namespace SizeFreeMidpoint

def A : List Nat := [0,1,2,5,6,8,11,12,14,15]
def B : List Nat := [0,1,2,6,10,11,12,14,15]

def pairs (s : List Nat) (d : Nat) : Nat :=
  (s.map fun x => (s.filter fun y => y == x + d).length).sum % 3

def triples (s : List Nat) (depth : Nat) : Nat :=
  (s.map fun x => (s.map fun y =>
    (s.filter fun z => ((x+y-2*z)+(2*z-(x+y))) == 30-depth).length).sum).sum % 3

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem collision :
    A.length = 10 ∧ B.length = 9 ∧
    ((List.range 15).map fun i => pairs A (i+1)) =
      ((List.range 15).map fun i => pairs B (i+1)) ∧
    ((List.range 7).map (triples A)) = ((List.range 7).map (triples B)) ∧
    triples A 7 ≠ triples B 7 := by decide

#print axioms collision
end SizeFreeMidpoint
