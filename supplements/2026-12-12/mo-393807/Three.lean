import Ranks
open Finset Real
namespace Recovery

noncomputable def lo (a b : ℝ) : ℝ := if b < a then 2 else -1
noncomputable def hi (a b : ℝ) : ℝ := if b ≤ a then 1 else -2
noncomputable def score (a b c : ℝ) := lo a b * lo a c + hi a b * hi a c

/-- Symmetrization over three samples, including ties. -/
lemma three (a b c : ℝ) : score a b c + score b c a + score c a b ≤ 6 := by
  unfold score lo hi
  simp only [← not_lt, ite_not]
  split_ifs <;> first | norm_num1; done | linarith

variable {Ω : Type}

lemma cyclic (s : Finset Ω) (f : Ω → Ω → Ω → ℝ) :
    ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, f y z x =
    ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, f x y z := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma triple_sum (s : Finset Ω) (f : Ω → ℝ) :
    ∑ x ∈ s, ((∑ y ∈ s, lo (f x) (f y))^2 + (∑ y ∈ s, hi (f x) (f y))^2) ≤
      2 * (s.card : ℝ)^3 := by
  let p := fun x y z => score (f x) (f y) (f z)
  have h : ∑ x ∈ s, ∑ y ∈ s, ∑ z ∈ s, (p x y z + p y z x + p z x y) ≤
      ∑ _x ∈ s, ∑ _y ∈ s, ∑ _z ∈ s, (6:ℝ) :=
    sum_le_sum fun _ _ => sum_le_sum fun _ _ => sum_le_sum fun _ _ => three _ _ _
  have E := cyclic s p
  have E' := cyclic s (fun x y z => p y z x)
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul] at h
  rw [E',E] at h
  have S : ∀ x, ∑ y ∈ s, ∑ z ∈ s, p x y z =
      (∑ y ∈ s, lo (f x) (f y))^2 + (∑ y ∈ s, hi (f x) (f y))^2 := by
    intro x
    simp only [p,score,sum_add_distrib,← mul_sum,← sum_mul,sq]
  simp_rw [S] at h
  linarith
end Recovery
