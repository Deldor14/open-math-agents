import OMAReductions.R_arxiv_1905_02856_R2

/-!
Credit: @Deldor14. Minimize the multilinear energy one coordinate
at a time. No independence or measurability assumptions are needed.
-/
open Finset

theorem OMA.solution : OMA.R_arxiv_1905_02856_R2.H2 := by
  classical
  intro V _ E simple z hz
  let Q (w : V → ℝ) := ∑ e ∈ E, w e.1 * w e.2
  have one (w : V → ℝ) (hw : ∀ i, |w i| ≤ 2) (i : V) :
      ∃ a : ℝ, (a = 2 ∨ a = -2) ∧ Q (Function.update w i a) ≤ Q w := by
    let u (a : ℝ) := Function.update w i a
    have eq : (2 + w i) * Q (u 2) + (2 - w i) * Q (u (-2)) = 4 * Q w := by
      unfold Q
      simp only [Finset.mul_sum,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e he => ?_
      have h := simple e he
      by_cases a : e.1 = i
      · have b : e.2 ≠ i := fun b => h (a.trans b.symm)
        simp only [u,a,Function.update_self,Function.update_of_ne b]
        ring
      by_cases b : e.2 = i
      · simp only [u,b,Function.update_self,Function.update_of_ne a]
        ring
      simp only [u,Function.update_of_ne a,Function.update_of_ne b]
      ring
    obtain ⟨hl,hu⟩ := abs_le.mp (hw i)
    rcases le_total (Q (u 2)) (Q (u (-2))) with h|h
    · exact ⟨2,Or.inl rfl,by change Q (u 2) ≤ _; nlinarith [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hu)]⟩
    exact ⟨-2,Or.inr rfl,by change Q (u (-2)) ≤ _
                            nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ 2 + w i by linarith)]⟩
  have many (S : Finset V) : ∃ w : V → ℝ, Q w ≤ Q z ∧ (∀ i, |w i| ≤ 2) ∧
      ∀ i ∈ S, w i = 2 ∨ w i = -2 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨z,le_rfl,hz,by simp⟩
    | @insert i S hi ih =>
      obtain ⟨w,h,hb,hs⟩ := ih
      obtain ⟨a,ha,le⟩ := one w hb i
      refine ⟨_,le.trans h,fun j => ?_,fun j hj => ?_⟩
      · by_cases ji : j = i
        · rcases ha with rfl|rfl <;> simp [ji]
        simpa [Function.update_of_ne ji] using hb j
      · by_cases ji : j = i
        · simpa [ji] using ha
        rw [Function.update_of_ne ji]
        exact hs j ((mem_insert.mp hj).resolve_left ji)
  obtain ⟨w,le,_,bound⟩ := many univ
  let side (i : V) := decide (w i = 2)
  refine ⟨side,le_trans (le_of_eq ?_) le⟩
  have eq (e : V × V) :
      4 - 8 * (if side e.1 ≠ side e.2 then (1:ℝ) else 0) = w e.1 * w e.2 := by
    rcases bound e.1 (mem_univ _) with a|a <;>
      rcases bound e.2 (mem_univ _) with b|b <;> norm_num [side,a,b]
  have h := Finset.sum_congr (s₁ := E) rfl (fun e _ => eq e)
  simpa only [Q, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_boole, mul_comm (E.card : ℝ) 4] using h
