import WeightedDefect

/-! Contraction of the off-diagonal Gaussian midpoint weights when an
integer progression-free alphabet is dilated. -/

namespace Erdos142DefectDilation
open Finset Erdos142WeightedDefect

noncomputable def atCenter (κ : ℝ) (B : Finset ℕ) (y : ℕ) :=
  ∑ x ∈ B, ∑ z ∈ B, weight κ x y z

private theorem contract {κ κ' : ℝ} {H x y z : ℕ} (change : κ ≤ κ'*(H:ℝ)^2)
    (off : x+z ≠ y+y) :
    weight κ' (H*x) (H*y) (H*z) ≤ Real.exp (-(κ'*(H:ℝ)^2-κ))*weight κ x y z := by
  have dist : 1 ≤ |(x:ℝ)+z-2*y| := by
    rcases lt_or_gt_of_ne off with h|h
    · have h' : (x:ℝ)+z+1 ≤ y+y := by exact_mod_cast h
      exact (show (1:ℝ) ≤ -((x:ℝ)+z-2*y) by linarith).trans (neg_le_abs _)
    · have h' : (y:ℝ)+y+1 ≤ x+z := by exact_mod_cast h
      exact (show (1:ℝ) ≤ (x:ℝ)+z-2*y by linarith).trans (le_abs_self _)
  have sq := (sq_le_sq₀ (zero_le_one' ℝ) (abs_nonneg _)).2 dist
  rw [one_pow,sq_abs] at sq
  unfold weight
  rw [←Real.exp_add]
  apply Real.exp_le_exp.mpr
  push_cast
  nlinarith only [mul_le_mul_of_nonneg_left sq (sub_nonneg.mpr change)]

/-- Every retained centre of a 3-AP-free alphabet has a unique unit diagonal
term. Its other weights decay by at least exp(−(κ'H²−κ)). -/
theorem center_dilation {κ κ' : ℝ} (H : ℕ) (hH : 0 < H) (change : κ ≤ κ'*(H:ℝ)^2)
    (B : Finset ℕ) (free : ThreeAPFree (B : Set ℕ)) {y : ℕ} (hy : y ∈ B) :
    atCenter κ' (B.image (H*·)) (H*y) ≤
      1+Real.exp (-(κ'*(H:ℝ)^2-κ))*(atCenter κ B y-1) := by
  let g := Real.exp (-(κ'*(H:ℝ)^2-κ))
  have inj : Set.InjOn (H*·) (B : Set ℕ) :=
    fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hH h
  unfold atCenter
  simp_rw [sum_image (fun _ ha _ hb h => inj ha hb h)]
  calc
    _ ≤ ∑ x ∈ B, ∑ z ∈ B, ((if x=y ∧ z=y then 1-g else 0) + g*weight κ x y z) := by
      refine sum_le_sum (fun x hx => sum_le_sum (fun z hz => ?_))
      by_cases eq : x=y ∧ z=y
      · obtain ⟨hxy,hzy⟩ := eq
        subst x z
        have d0 (u : ℕ) (k : ℝ) : weight k u u u = 1 := by
          unfold weight
          rw [show (u:ℝ)+u-2*u=0 by ring]
          simp
        simp only [and_self,if_true,d0,mul_one]
        linarith
      · rw [if_neg eq,zero_add]
        apply contract change
        intro ap
        have same : x=y := free hx hy hz ap
        exact eq ⟨same,by omega⟩
    _ = _ := by
      simp_rw [sum_add_distrib,←mul_sum]
      have diagonal : (∑ x ∈ B, ∑ z ∈ B, if x=y ∧ z=y then 1-g else 0) = 1-g := by
        simp_rw [ite_and]
        simp [hy,sum_ite_irrel]
      rw [diagonal]
      change 1-g+g*_ = 1+g*(_-1)
      ring

#print axioms center_dilation
end Erdos142DefectDilation
