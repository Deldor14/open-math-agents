import PrattCore
import Proof144Part0
import Proof144Part1
import Proof144Part2
import Proof144Part3
import Proof144Part4

namespace ProductCheck
open SafeWindows Finset
set_option maxRecDepth 30000
set_option maxHeartbeats 15000000

private theorem table144 :
    ((List.range 210).all fun a => valid rows7 144 3 7 a 210 a) = true := by
  apply List.all_eq_true.mpr
  intro a mem
  have ha := List.mem_range.mp mem
  by_cases hn : a < 55
  · exact section144_0 a (by omega) hn
  by_cases hn : a < 96
  · exact section144_1 a (by omega) hn
  by_cases hn : a < 142
  · exact section144_2 a (by omega) hn
  by_cases hn : a < 171
  · exact section144_3 a (by omega) hn
  exact section144_4 a (by omega) ha

open PrimeCheck
private theorem p2 : Nat.Prime 2 := by decide +kernel
private theorem p3 : Nat.Prime 3 := by decide +kernel
private theorem p7 : Nat.Prime 7 := by decide +kernel
private theorem p17 : Nat.Prime 17 := by decide +kernel
private theorem p4999 : Nat.Prime 4999 := check 4999 3 [2, 3, 7, 7, 17] ⟨p2, p3, p7, p7, p17, True.intro⟩ (by decide +kernel)
private theorem p19997 : Nat.Prime 19997 := check 19997 2 [2, 2, 4999] ⟨p2, p2, p4999, True.intro⟩ (by decide +kernel)

theorem sharp144 : Window 7 144 ∧ ¬ Window 7 143 := by
  constructor
  · exact certify 7 144 3 (by decide) rows7 table144
  · exact refuteWindow 7 143 3829866450572529 (by decide) {13,17,67,11,43,181,19997}
      (by simp only [mem_insert, mem_singleton]; rintro p (rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> first | exact p19997 | decide +kernel)
      (by decide +kernel) (by
        have prod : (210*∏ p ∈ ({13,17,67,11,43,181,19997} : Finset ℕ), p) = 5323422469034670 :=
          by decide +kernel
        rw [prod]
        decide +kernel)

theorem first144 : HitWindow 7 144 ∧ ¬ HitWindow 7 143 := by
  simpa only [← local_to_first] using sharp144

end ProductCheck
#print axioms ProductCheck.sharp144
#print axioms ProductCheck.first144
