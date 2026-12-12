import OMAReductions.R_Green49_green_49_R1
import Mathlib

/-! Ruzsa covering for the popular subset from Marton’s theorem. -/

open Finset
open scoped Pointwise

theorem OMA.solution : OMA.R_Green49_green_49_R1.H2 := by
  intro n A B W K k1 doubling bne ba sub mass
  have mono : A+B ⊆ A+A := by gcongr
  have bound : ((A+B).card : ℝ) ≤ K^13*B.card := calc
    ((A+B).card : ℝ) ≤ (A+A).card := by exact_mod_cast card_le_card mono
    _ ≤ K*A.card := doubling
    _ ≤ K*(K^12*B.card) := by gcongr
    _ = K^13*B.card := by ring
  obtain ⟨F,_,fcard,cov⟩ := ruzsa_covering_add bne bound
  refine ⟨F,fcard,?_⟩
  intro x hx
  obtain ⟨y,hy,z,hz,eq⟩ := mem_add.mp (cov hx)
  exact Set.mem_add.mpr ⟨y,hy,z,sub hz,eq⟩
