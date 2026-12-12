import SquareTransfer
namespace TruncatedSquare.SquareBounds
open OMA.S_oeis_a249565
open TruncatedSquare Filter Topology

private theorem scale (d : Dir) (s : Mask) (f : Dir → Mask → ℝ) (c k : ℝ) :
    evalStep d s f c * k = evalStep d s (fun e t => f e t*k) (c*k) := by
  unfold evalStep
  split_ifs <;> ring

private theorem monoStep (d : Dir) (s : Mask) (f g : Dir → Mask → ℝ) {a b : ℝ}
    (h : ∀ e t, e∈t → f e t ≤ g e t) (hab : a ≤ b) :
    evalStep d s f a ≤ evalStep d s g b := by
  unfold evalStep
  gcongr <;> split_ifs <;> first | rfl | exact h _ _ (Finset.mem_insert_self _ _)

private theorem modelStep (u : Bool) (n : ℕ) (d : Dir) (s : Mask) :
    (model u (n+1) d s : ℝ) = evalStep d s (fun e t => model u n e t)
       (if allowed u d s then (model u n (d+2) {d+2} : ℝ) else 0) := by
  simp only [model,step,evalStep,allowed,Nat.cast_add]
  cases u <;> simp only [Bool.false_eq_true, if_true, if_false] <;> split_ifs <;> simp only [Nat.cast_zero]

theorem upperModel (r : ℝ) (hr : 1 ≤ r) (hpoly : entry r true ≤ r^4)
    (n : ℕ) (d : Dir) (s : Mask) (hd : d ∈ s) :
    (model true n d s : ℝ) ≤ weight r true d s*r^n := by
  induction n generalizing d s with
  | zero => simpa [model] using one_le_weight r hr d s hd
  | succ n ih =>
    rw [modelStep,pow_succ]
    rw [show weight r true d s * (r^n*r) = (r*weight r true d s)*r^n by ring,
      balance r true d s hd,scale]
    apply monoStep
    · exact ih
    · split_ifs
      · have ht := ih (d+2) {d+2} (Finset.mem_singleton_self _)
        rw [entryWeight r true _ (Or.inl rfl)] at ht
        exact ht.trans (mul_le_mul_of_nonneg_right hpoly (pow_nonneg (zero_le_one.trans hr) _))
      · simp

theorem lowerModel (r : ℝ) (hr : 1 ≤ r) (hpoly : r^4 ≤ entry r false)
    (n : ℕ) (d : Dir) (s : Mask) (hd : d ∈ s) :
    weight r false d s*r^n ≤ (model false n d s : ℝ)*(15*r^3) := by
  induction n generalizing d s with
  | zero => simpa [model] using weightBound r hr false d s
  | succ n ih =>
    rw [modelStep,pow_succ]
    rw [show weight r false d s * (r^n*r) = (r*weight r false d s)*r^n by ring,
      balance r false d s hd,scale,scale]
    apply monoStep
    · exact ih
    · split_ifs with h
      · have he : 2 ≤ (d+2).val := by
          change d.val < 2 at h
          exact (show ∀ e : Dir, e.val < 2 → 2 ≤ (e+2).val by decide) d h
        have ht := ih (d+2) {d+2} (Finset.mem_singleton_self _)
        rw [entryWeight r false _ (Or.inr he)] at ht
        exact (mul_le_mul_of_nonneg_right hpoly (pow_nonneg (zero_le_one.trans hr) _)).trans ht
      · simp
end TruncatedSquare.SquareBounds
