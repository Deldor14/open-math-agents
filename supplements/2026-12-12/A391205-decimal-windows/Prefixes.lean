import Leading
namespace SevenLeading
/-- Ancestors rejected by the interval test are rejected at every length below them. -/
theorem surviving_of_miss {m : ℕ} (miss : ¬∃ k i : ℕ, k ≤ 14 ∧ m^k/10^i%10=7)
    (d s : ℕ) (lo : 10^d ≤ m/10^s) (hi : m/10^s < 10^(d+1)) :
    m/10^s ∈ surviving d := by
  have noHit (i : ℕ) : hits (m/10^i)=false := by
    cases e : hits (m/10^i) with
    | false => rfl
    | true => exact (miss (hits_sound e)).elim
  induction d generalizing s with
  | zero =>
    simp only [surviving,List.mem_filter,List.mem_range]
    exact ⟨by simpa using hi,by simp [noHit,show m/10^s ≠ 0 by simpa using (Nat.ne_of_gt lo)]⟩
  | succ d ih =>
    let v := m/10^s
    have eq : m/10^(s+1) = v/10 := by simp [v,pow_succ,Nat.div_div_eq_div_mul]
    have prev := ih (s+1) (by rw [eq]; exact (Nat.le_div_iff_mul_le (by decide)).mpr (by simpa [pow_succ,v] using lo))
      (by rw [eq]; exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa only [pow_succ,v] using hi))
    simp only [surviving,List.mem_filter,List.mem_flatMap,List.mem_map,List.mem_range]
    refine ⟨⟨m/10^(s+1),prev,v%10,Nat.mod_lt _ (by decide),?_⟩,by simp [noHit]⟩
    rw [eq]; change 10*(v/10)+v%10=v; omega
end SevenLeading
