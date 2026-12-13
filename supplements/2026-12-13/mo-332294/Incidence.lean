import Mathlib.LinearAlgebra.Matrix.Determinant.TotallyUnimodular
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! Total unimodularity for rectangular incidence matrices with omitted vertices.
The proof uses the elementary one-entry expansion and the zero row-sum case.
Credit: @Deldor14 for MO 332294. -/
namespace Tiling
open Matrix Finset
variable {E I V : Type} [DecidableEq V]

def incidence (s t : E → V) (v : I → V) : Matrix E I ℤ :=
  of fun i j => (if s i = v j then 1 else 0) - (if t i = v j then 1 else 0)

private lemma incMinor {n : ℕ} (a b c : Fin n → V) (hc : Function.Injective c) :
    (incidence a b c).det ∈ Set.range SignType.cast := by
  induction n with
  | zero => use 1; simp
  | succ n ih =>
    let M := incidence a b c
    by_cases h : ∀ i, (∃ j, a i = c j) ∧ (∃ j, b i = c j)
    · use 0
      rw [SignType.coe_zero,eq_comm,← Matrix.exists_mulVec_eq_zero_iff]
      refine ⟨fun _ => 1, fun he => one_ne_zero (congrFun he 0), ?_⟩
      ext i
      obtain ⟨⟨j,hj⟩,⟨k,hk⟩⟩ := h i
      simp [mulVec,dotProduct,incidence,hj,hk,hc.eq_iff,sum_sub_distrib]
    · have sparse : ∃ i j, ∀ k, k ≠ j → M i k = 0 := by
        obtain ⟨i,hi⟩ := not_forall.mp h
        by_cases ha : ∃ j, a i = c j
        · have hb := not_exists.mp (show ¬ ∃ j, b i = c j from fun hh => hi ⟨ha,hh⟩)
          obtain ⟨j,hj⟩ := ha
          exact ⟨i,j,fun k hk => by simp [M,incidence,hj,hc.eq_iff,hb k,Ne.symm hk]⟩
        · have aa := not_exists.mp ha
          by_cases hb : ∃ j, b i = c j
          · obtain ⟨j,hj⟩ := hb
            exact ⟨i,j,fun k hk => by simp [M,incidence,hj,hc.eq_iff,aa k,Ne.symm hk]⟩
          · exact ⟨i,0,fun k _ => by simp [M,incidence,aa k,not_exists.mp hb k]⟩
      obtain ⟨i,j,hij⟩ := sparse
      have entry : M i j ∈ Set.range SignType.cast := by
        simp only [M,incidence,of_apply]
        split_ifs
        · use 0; simp
        · use 1; simp
        · use -1; simp
        · use 0; simp
      change M.det ∈ _
      rw [det_succ_row M i, Fintype.sum_eq_single j (fun k h => by rw [hij k h,mul_zero,zero_mul])]
      change _ ∈ MonoidHom.mrange SignType.castHom.toMonoidHom
      refine mul_mem (mul_mem (pow_mem ?_ _) entry) ?_
      · use -1; simp
      · exact ih (a ∘ i.succAbove) (b ∘ i.succAbove) (c ∘ j.succAbove)
          (hc.comp Fin.succAbove_right_injective)

lemma incTU (s t : E → V) (v : I → V) (hv : Function.Injective v) :
    (incidence s t v).IsTotallyUnimodular := by
  intro k f g _ hg
  exact incMinor (s ∘ f) (t ∘ f) (v ∘ g) (hv.comp hg)
end Tiling
