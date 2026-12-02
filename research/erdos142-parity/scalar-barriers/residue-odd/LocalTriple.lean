import OddShellWitness

namespace LocalTriple
open OddShellWitness

def triple (s : List Nat) (a k : Nat) :=
  (s.filter fun x => s.contains (x+a) && s.contains (x+k)).length

set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

theorem support_check : ((List.range 370).filter fun i =>
    large.contains i != (rev small).contains i) =
    [174,175,176,177,178,179,184,190,191,192,193,194,195] := by decide

theorem fixed_steps : [triple large 1 2, triple large 2 4, triple large 3 6] = [42,48,47] ∧
    [triple small 1 2, triple small 2 4, triple small 3 6] = [42,48,48] := by decide

theorem span_three : triple large 1 3 + triple large 2 3 = 86 ∧
    triple small 1 3 + triple small 2 3 = 87 := by decide

theorem stays_inside (lo hi a q : Nat) (h₁ : lo ≤ a) (h₂ : a ≤ hi)
    (h₃ : hi-lo ≤ 174) (h₄ : q+174 ≤ a) (h₅ : a ≤ q+195) :
    q ≤ lo ∧ hi ≤ q+369 := by omega

#print axioms support_check
#print axioms fixed_steps
#print axioms span_three
#print axioms stays_inside
end LocalTriple
