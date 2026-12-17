import OMAReductions.R_arxiv_1808_00455_R1

/-! Mark one element in each r-set. After dividing by the size of the
ground set, strict increase follows from Pascal at the top step. -/
theorem OMA.solution : OMA.R_arxiv_1808_00455_R1.H1 := by
  intro k r a hr rk pos lt
  have one : 1 ≤ r := by omega
  have strict : (a-1).choose (r-1) < (k-1).choose (r-1) := by
    have low := Nat.choose_le_choose (r-1) (show a-1 ≤ k-2 by omega)
    have plus := Nat.choose_pos (show r-2 ≤ k-2 by omega)
    have recu : (k-1).choose (r-1) = (k-2).choose (r-2) + (k-2).choose (r-1) := by
      have p := Nat.choose_succ_succ (k-2) (r-2)
      rw [show (k-2).succ = k-1 by omega, show (r-2).succ = r-1 by omega] at p
      exact p
    omega
  have mark (n : ℕ) : n.choose r * r = n * (n-1).choose (r-1) := by
    simpa using Nat.choose_mul (n := n) one
  change k * a.choose r < a * k.choose r
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le r)
  rw [Nat.mul_assoc,mark,Nat.mul_assoc a,mark,← Nat.mul_assoc,← Nat.mul_assoc,
    Nat.mul_comm k a]
  exact Nat.mul_lt_mul_of_pos_left strict (Nat.mul_pos pos (by omega))
