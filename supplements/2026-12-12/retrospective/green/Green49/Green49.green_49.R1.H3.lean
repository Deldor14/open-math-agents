import OMAReductions.R_Green49_green_49_R1
import Mathlib

/-! Refining a cover by cosets of a subspace of comparable cardinality. -/

open Finset
open scoped Pointwise

theorem OMA.solution : OMA.R_Green49_green_49_R1.H3 := by
  intro n A F W K ne k1 count size cov
  classical
  have kpos : 0 < K := by linarith
  by_cases small : Nat.card W ≤ A.card
  · refine ⟨W,F,small,?_,cov⟩
    have mono : K^13 ≤ K^24 := pow_le_pow_right₀ k1 (by decide)
    linarith [show 0 ≤ K^24 by positivity]
  obtain ⟨V,va,av,vw⟩ := ZModModule.exists_submodule_subset_card_le Nat.prime_two W
    (le_of_not_ge small) ne.card_pos.ne'
  obtain ⟨S,hs,cs⟩ := V.toAddSubgroup.exists_left_transversal_of_le (H:=W.toAddSubgroup) vw
  change S + (V : Set (𝔽₂ n)) = (W : Set (𝔽₂ n)) at hs
  change Nat.card S * Nat.card V = Nat.card W at cs
  let T := S.toFinite.toFinset
  have et : (T : Set (𝔽₂ n))=S := S.toFinite.coe_toFinset
  have ct : T.card=Nat.card S := by simp [T]
  have vp : 0 < (Nat.card V : ℝ) := by exact_mod_cast (Nat.card_pos : 0 < Nat.card V)
  have sc : (T.card : ℝ) ≤ 2*K^11 := by
    apply le_of_mul_le_mul_right (a:= (Nat.card V : ℝ)) _ vp
    rw [ct,←Nat.cast_mul,cs]
    calc
      (Nat.card W : ℝ) ≤ K^11*A.card := size
      _ ≤ K^11*(2*Nat.card V) := by
        gcongr
        exact_mod_cast av.le
      _ = 2*K^11*Nat.card V := by ring
  refine ⟨V,F+T,va,?_,?_⟩
  · calc
      ((F+T).card : ℝ) ≤ (F.card : ℝ)*T.card := by exact_mod_cast card_add_le
      _ ≤ K^13*(2*K^11) := by gcongr
      _ = 2*K^24 := by ring
  · rw [Finset.coe_add,et,add_assoc,hs]
    exact cov
