import OMAReductions.R_opg_3_colourability_of_arrangements_of_great_circles_R2
/-!
Every crossing point is represented by exactly one of the two opposite rays
of a cross product. The common support is two circles. We label by an ordered
pair, reversing the order when the positive ray points to the antipode.
-/
open OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2
open OMA.S_opg_3_colourability_of_arrangements_of_great_circles
open scoped Matrix

namespace SignedCircles

lemma inner_dot (x : EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → ℝ) :
    inner ℝ x (WithLp.toLp 2 w) = ⇑x ⬝ᵥ w := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  simp

lemma triple_ne {a b c : EuclideanSpace ℝ (Fin 3)}
    (h : LinearIndependent ℝ ![a,b,c]) : ⇑a ⬝ᵥ (⇑b ⨯₃ ⇑c) ≠ 0 := by
  rw [triple_product_eq_det]
  let M : Matrix (Fin 3) (Fin 3) ℝ := ![⇑a,⇑b,⇑c]
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det M).mp
  apply Matrix.linearIndependent_rows_iff_isUnit.mp
  let e := WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)
  have he : LinearIndependent ℝ (e.toLinearMap ∘ ![a,b,c]) := by
    rw [LinearMap.linearIndependent_iff_of_injOn _ e.injective.injOn]
    exact h
  have hrow : M.row = e.toLinearMap ∘ ![a,b,c] := by
    funext u
    fin_cases u <;> rfl
  rw [hrow]
  exact he
end SignedCircles
open SignedCircles

theorem OMA.solution : OMA.R_opg_3_colourability_of_arrangements_of_great_circles_R2.H1 := by
  intro k n hk hlin
  let v : Fin k → Fin 3 → ℝ := fun i => ⇑(n i)
  have gen : ∀ i j l, i ≠ j → i ≠ l → j ≠ l → v l ⬝ᵥ (v i ⨯₃ v j) ≠ 0 :=
    fun i j l hij hil hjl => triple_ne (hlin l i j hil.symm hjl.symm hij)
  refine ⟨gen,?_⟩
  rintro p ⟨i,j,hij,hi,hj⟩
  let w := WithLp.toLp 2 (v i ⨯₃ v j)
  have ew : ∀ m, inner ℝ (n m) w = v m ⬝ᵥ (v i ⨯₃ v j) :=
    fun m => inner_dot (n m) _
  have wi : inner ℝ (n i) w = 0 := (ew i).trans (dot_self_cross _ _)
  have wj : inner ℝ (n j) w = 0 := (ew j).trans (dot_cross_self _ _)
  obtain ⟨l, hil, hjl⟩ := exists_third_index hk i j
  have hw : w ≠ 0 := by
    intro e
    apply gen i j l hij hil hjl
    rw [← ew,e,inner_zero_right]
  let x := ‖w‖⁻¹ • w
  have hpos : 0 < ‖w‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hw)
  have nx : ‖x‖ = 1 := by
    rw [show x = ‖w‖⁻¹ • w from rfl, norm_smul, Real.norm_eq_abs, abs_of_pos hpos,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]
  have xi : OnCircle (n i) x := ⟨nx,by simp [x,real_inner_smul_right,wi]⟩
  have xj : OnCircle (n j) x := ⟨nx,by simp [x,real_inner_smul_right,wj]⟩
  have hp : ∀ m, i ≠ m → j ≠ m → 0 < inner ℝ (n m) x * (v m ⬝ᵥ (v i ⨯₃ v j)) := by
    intro m him hjm
    unfold x
    rw [real_inner_smul_right, ew, mul_assoc]
    exact mul_pos hpos (mul_self_pos.mpr (gen i j m hij him hjm))
  rcases two_circles_antipodal hk hlin hij xi xj hi hj with e|e
  · exact ⟨i,j,hij,hi,hj,by rw [e]; exact hp⟩
  refine ⟨j,i,hij.symm,hj,hi,?_⟩
  intro m hjm him
  change 0 < inner ℝ (n m) p * (v m ⬝ᵥ (v j ⨯₃ v i))
  rw [e,inner_neg_right,← cross_anticomm,dotProduct_neg,neg_mul_neg]
  exact hp m him hjm
