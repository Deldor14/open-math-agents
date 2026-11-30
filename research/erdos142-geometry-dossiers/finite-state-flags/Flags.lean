import Mathlib
namespace FiniteWindowFlags

theorem constants {G K : Type*} [AddCommGroup G] [AddCommGroup K] (C : G → K)
    (h : ∀ a b, C a + C b + C (-(a+b)) = 0) :
    ∃ H : G →+ K, (3 : ℕ) • C 0 = 0 ∧ ∀ x, C x = H x + C 0 := by
  have h0 := h 0 0
  simp only [add_zero, neg_zero] at h0
  have hadd (a b : G) : C (a+b) - C 0 = (C a - C 0) + (C b - C 0) := by
    have h1 := h a b
    have h2 := h (a+b) 0
    simp only [add_zero] at h2
    have hc : C (a+b) + C 0 = C a + C b := add_right_cancel (h2.trans h1.symm)
    calc
      C (a+b) - C 0 = (C (a+b) + C 0) - C 0 - C 0 := by abel
      _ = _ := by rw [hc]; abel
  let H : G →+ K :=
    { toFun := fun x => C x - C 0
      map_zero' := sub_self _
      map_add' := hadd }
  refine ⟨H, ?_, ?_⟩
  · simpa only [succ_nsmul, zero_nsmul, zero_add] using h0
  · intro x
    change C x = (C x - C 0) + C 0
    abel

theorem equal_increments {G : Type*} [AddCommGroup G] (f : ℕ → G) (n : ℕ)
    (h : ∀ i, i < n → f (i+1) - f i = f 1 - f 0)
    (ht : n • (f 1 - f 0) = 0) : f n = f 0 := by
  have aux (k : ℕ) (hk : k ≤ n) : f k = f 0 + k • (f 1 - f 0) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := h k (by omega)
      rw [succ_nsmul, ← add_assoc, ← ih (by omega)]
      exact sub_eq_iff_eq_add'.mp hstep
  simpa [ht] using aux n le_rfl

theorem reflected_offset {G : Type*} [AddCommGroup G] (b : G)
    (hb : (3 : ℕ) • b = 0) : -(b+b) = b := by
  simp only [succ_nsmul, zero_nsmul, zero_add] at hb
  calc
    -(b+b) = -(b+b) + 0 := by simp
    _ = -(b+b) + (b+b+b) := by rw [hb]
    _ = b := by abel

#print axioms constants
#print axioms equal_increments
#print axioms reflected_offset
end FiniteWindowFlags
