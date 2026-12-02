import StepEqual

namespace DefectControl
open OddShellFlanks (leftC leftD)
open StepEqual (pack digit)

-- Translate the signed cross-flank defect by 202 to get nonnegative offsets.
def pos : Nat := 2 * pack leftC 1 * pack (leftD.map (181-·)) 1 *
  pack ([0,1,2,3,4,5,10].map (21-·)) 2
def neg : Nat := 2 * pack leftC 1 * pack (leftD.map (181-·)) 1 *
  pack ([16,17,18,19,20,21].map (21-·)) 2
def sym (v i : Nat) := digit v (202+i) + digit v (202-i)
set_option exponentiation.threshold 40000
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem edge : sym pos 192 % 5 = (sym neg 192 + 1) % 5 ∧
  (List.range 10).all (fun i => sym pos (193+i) % 5 == sym neg (193+i) % 5) = true := by decide

theorem wedge (i j : Nat) (h : i < j) : 192 < 192+j-i ∧ 192 < 192+j+i := by omega
#print axioms edge
#print axioms wedge
end DefectControl
