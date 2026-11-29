import Mathlib

namespace ContinuousScore

theorem positive_part_mix (p x y : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    max (p*x+(1-p)*y) 0 ≤ p*max x 0+(1-p)*max y 0 := by
  apply max_le
  · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hp)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hq))
  · exact add_nonneg (mul_nonneg hp (le_max_right _ _))
      (mul_nonneg (sub_nonneg.mpr hq) (le_max_right _ _))

theorem threshold_minorant (x k : ℝ) (event : Prop) [Decidable event] :
    (if event then k-x else 0) ≤ max (k-x) 0 := by
  by_cases h : event
  · simp [h]
  · simp [h]

theorem clipped_identity (x a b : ℝ) (h : a < b) :
    max (b-x) 0 - max (a-x) 0 = min (b-a) (max (b-x) 0) := by
  rcases le_total x a with hxa | hax
  · rw [max_eq_left (by linarith : 0 ≤ b-x), max_eq_left (by linarith : 0 ≤ a-x),
        min_eq_left (by linarith : b-a ≤ b-x)]
    ring
  · rw [max_eq_right (by linarith : a-x ≤ 0), sub_zero, min_eq_right]
    exact max_le (by linarith) (by linarith)

theorem shift_target {G : Type*} [AddCommGroup G] (x y z a d : G)
    (h : x+y+z=a+(d+d+d)) : (x-d)+(y-d)+(z-d)=a := by
  calc
    _ = (x+y+z)-(d+d+d) := by abel
    _ = a := by rw [h]; abel

#print axioms positive_part_mix
#print axioms threshold_minorant
#print axioms clipped_identity
#print axioms shift_target
end ContinuousScore
