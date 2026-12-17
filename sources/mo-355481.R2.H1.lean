import OMAReductions.R_mo_355481_R2
/-!
The directed coarea formula counts the integer thresholds crossed by each
arc. A downward or constant arc crosses none in the positive direction.
-/
open Finset
theorem OMA.solution : OMA.R_mo_355481_R2.H1 := by
  intro n A f d hf
  simp_rw [← Finset.sum_boole]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [Finset.sum_boole]
  have eq : (range d).filter (fun i => f e.1 ≤ i ∧ i < f e.2) = Ico (f e.1) (f e.2) := by
    ext i
    simp only [mem_filter,mem_range,mem_Ico]
    have := hf e.2
    omega
  rw [eq,Nat.card_Ico]
