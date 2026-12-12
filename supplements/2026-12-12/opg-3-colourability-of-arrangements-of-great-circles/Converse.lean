import Arc
import H1
open OMA.S_opg_3_colourability_of_arrangements_of_great_circles
open OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2
open scoped Matrix
namespace SignedCircles

lemma labels {k : ℕ} (z : Fin k → Fin 3 → ℤ) (hk : 3 ≤ k)
    (gen : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → z l ⬝ᵥ (z i ⨯₃ z j) ≠ 0) :
    ∃ (n : Fin k → EuclideanSpace ℝ (Fin 3)) (p : Fin k → Fin k → EuclideanSpace ℝ (Fin 3)),
      (∀ i j l, i ≠ j → i ≠ l → j ≠ l → LinearIndependent ℝ ![n i,n j,n l]) ∧
      ∀ i j, i ≠ j → OnCircle (n i) (p i j) ∧ OnCircle (n j) (p i j) ∧
        ∀ l, i ≠ l → j ≠ l → 0 < inner ℝ (n l) (p i j) * ((z l ⬝ᵥ (z i ⨯₃ z j) : ℤ) : ℝ) := by
  let v : Fin k → Fin 3 → ℝ := fun i j => z i j
  let n := fun i => WithLp.toLp 2 (v i)
  let w := fun i j => WithLp.toLp 2 (v i ⨯₃ v j)
  have he (i j l) : v l ⬝ᵥ (v i ⨯₃ v j) = ((z l ⬝ᵥ (z i ⨯₃ z j) : ℤ) : ℝ) := by
    simp [v, cross_apply, dotProduct, Fin.sum_univ_succ]
  refine ⟨n,fun i j => ‖w i j‖⁻¹ • w i j,?_,?_⟩
  · intro i j l hij hil hjl
    apply independent
    change v i ⬝ᵥ (v j ⨯₃ v l) ≠ 0
    rw [he]
    exact_mod_cast gen j l i hjl hij.symm hil.symm
  intro i j hij
  have E : ∀ l, inner ℝ (n l) (w i j) = v l ⬝ᵥ (v i ⨯₃ v j) :=
    fun l => inner_dot (n l) _
  have nz : ∀ l, i ≠ l → j ≠ l → inner ℝ (n l) (w i j) ≠ 0 := by
    intro l hil hjl
    rw [E,he]
    exact_mod_cast gen i j l hij hil hjl
  obtain ⟨l, hil, hjl⟩ := exists_third_index hk i j
  have hw : w i j ≠ 0 := by
    intro h
    exact nz l hil hjl (by rw [h,inner_zero_right])
  have hp : 0 < ‖w i j‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw)
  have hx : ‖‖w i j‖⁻¹ • w i j‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hp,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  refine ⟨⟨hx,?_⟩,⟨hx,?_⟩,?_⟩
  · rw [real_inner_smul_right,E,dot_self_cross,mul_zero]
  · rw [real_inner_smul_right,E,dot_cross_self,mul_zero]
  intro m him hjm
  rw [real_inner_smul_right, ← he, ← E,mul_assoc]
  exact mul_pos hp (mul_self_pos.mpr (nz m him hjm))

end SignedCircles
