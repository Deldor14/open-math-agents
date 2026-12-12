import Proof121Part0
import Proof121Part1

namespace ProductCheck
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000

theorem section121_2 (a : ℕ) (lo : 140 ≤ a) (hi : a < 210) :
    valid rows6 121 3 6 a 210 a = true := by
  let old := ([0,3,40,81,129,159,171,190] : List ℕ)
  let good := fun a => valid rows6 121 3 6 a 210 a
  have batch : ((List.range 70).all fun i =>
      decide (i+140 ∈ old) || good (i+140)) = true := by decide +kernel
  have row := List.all_eq_true.mp batch (a-140) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo,Bool.or_eq_true,decide_eq_true_eq] at row
  rcases row with mem|ok
  · exact List.all_eq_true.mp small121 a mem
  exact ok

end ProductCheck
#print axioms ProductCheck.section121_2


namespace ProductCheck
open SafeWindows Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000

private theorem table121 :
    ((List.range 210).all fun a => valid rows6 121 3 6 a 210 a) = true := by
  apply List.all_eq_true.mpr
  intro a mem
  have ha := List.mem_range.mp mem
  by_cases hn : a < 70
  · exact section121_0 a (by omega) hn
  by_cases hn : a < 140
  · exact section121_1 a (by omega) hn
  exact section121_2 a (by omega) ha

theorem sharp121 : Window 6 121 ∧ ¬ Window 6 120 := by
  constructor
  · exact certify 6 121 3 (by decide) rows6 table121
  · exact refuteWindow 6 120 283240285840 (by decide) {11,13,41,19,3623,17}
      (by simp only [mem_insert, mem_singleton]; rintro p (rfl|rfl|rfl|rfl|rfl|rfl) <;> decide +kernel)
      (by decide +kernel) (by decide +kernel)

theorem first121 : HitWindow 6 121 ∧ ¬ HitWindow 6 120 := by
  simpa only [← local_to_first] using sharp121

end ProductCheck
#print axioms ProductCheck.sharp121
#print axioms ProductCheck.first121
