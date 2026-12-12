import ProductSample

namespace ProductCheck
set_option maxRecDepth 20000
set_option maxHeartbeats 15000000

theorem section144_2 (a : ℕ) (lo : 96 ≤ a) (hi : a < 142) :
    valid rows7 144 3 7 a 210 a = true := by
  let old := ([0,3,40,81,129,159,171,190] : List ℕ)
  let good := fun a => valid rows7 144 3 7 a 210 a
  have batch : ((List.range 46).all fun i =>
      decide (i+96 ∈ old) || good (i+96)) = true := by decide +kernel
  have row := List.all_eq_true.mp batch (a-96) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel lo,Bool.or_eq_true,decide_eq_true_eq] at row
  rcases row with mem|ok
  · exact List.all_eq_true.mp small144 a mem
  exact ok

end ProductCheck
#print axioms ProductCheck.section144_2
