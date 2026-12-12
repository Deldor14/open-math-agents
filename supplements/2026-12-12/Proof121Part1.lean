import ProductSample

namespace ProductCheck
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000

theorem section121_1 (a : ℕ) (lo : 70 ≤ a) (hi : a < 140) :
    valid rows6 121 3 6 a 210 a = true := by
  let old := ([0,3,40,81,129,159,171,190] : List ℕ)
  let good := fun a => valid rows6 121 3 6 a 210 a
  have batch : ((List.range 70).all fun i =>
      decide (i+70 ∈ old) || good (i+70)) = true := by decide +kernel
  have row := List.all_eq_true.mp batch (a-70) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo,Bool.or_eq_true,decide_eq_true_eq] at row
  rcases row with mem|ok
  · exact List.all_eq_true.mp small121 a mem
  exact ok

end ProductCheck
#print axioms ProductCheck.section121_1
