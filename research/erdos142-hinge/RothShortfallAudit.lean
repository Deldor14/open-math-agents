import RothDefectShortfall

open Finset Erdos142DefectFrequency Erdos142DefectShortfall

namespace Erdos142ShortfallAudit

/-- A certified endpoint rank can be extended by q complete blocks and a suffix. -/
theorem block_upper (M q m t : ℕ) :
    rothNumberNat (M+q*m+t) ≤ rothNumberNat M + q*rothNumberNat m + rothNumberNat t := by
  have run : rothNumberNat (M+q*m) ≤ rothNumberNat M + q*rothNumberNat m := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.succ_mul,Nat.succ_mul,← Nat.add_assoc,← Nat.add_assoc]
      exact (rothNumberNat_add_le _ _).trans (Nat.add_le_add_right ih _)
  exact (rothNumberNat_add_le _ _).trans (Nat.add_le_add_right run _)

/-- If the cost of the remainder satisfies the stated arithmetic test,
the block upper bound is at least as strong as the missing-defect bound. -/
theorem dominated (M q m t : ℕ) (hm : 0 < m) (nontrivial : rothNumberNat m < m)
    (S : Finset ℕ) (sub : S ⊆ Ioc 0 M) (H : ℕ → ℕ)
    (fail : ∀ n ∈ S, ¬AllDefects n (H n)) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (width : ∀ n : ℕ, 0 < n → ((H n-1:ℕ):ℝ)*rothNumberNat n ≤ a*n)
    (cost : (m-rothNumberNat m)*rothNumberNat t ≤ (q*rothNumberNat m+t)*rothNumberNat m) :
    ((m:ℝ)/rothNumberNat m - 1) *
      (rothNumberNat M + (q:ℝ)*rothNumberNat m + rothNumberNat t) ≤
      (M:ℝ)+q*m+t+2*m+a*M-S.card := by
  have old := future_rank_bound M M m le_rfl hm S sub H fail ha ha' width
  have rp : (0:ℝ) < rothNumberNat m := by
    have f : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
    have one : 1 ≤ rothNumberNat m := by
      apply f.le_rothNumberNat
      · intro x hx; simp only [mem_singleton] at hx; omega
      · simp
    exact_mod_cast (show 0 < rothNumberNat m by omega)
  have c : ((m:ℝ)-rothNumberNat m)*rothNumberNat t ≤
      ((q:ℝ)*rothNumberNat m+t)*rothNumberNat m := by
    have lifted : ((m-rothNumberNat m:ℕ):ℝ)*rothNumberNat t ≤
        ((q:ℝ)*rothNumberNat m+t)*rothNumberNat m := by exact_mod_cast cost
    rwa [Nat.cast_sub nontrivial.le] at lifted
  have part : ((m:ℝ)/rothNumberNat m-1)*((q:ℝ)*rothNumberNat m+rothNumberNat t) ≤ q*(m:ℝ)+t := by
    apply (mul_le_mul_iff_of_pos_right rp).mp
    field_simp [rp.ne']
    nlinarith only [c]
  linarith only [old,part]

/-- All aligned horizons pass the test. At a nonaligned horizon a sufficient
test uses only the block rank, without needing the rank of the suffix. -/
theorem cost_of_horizon (q m t : ℕ) (rem : t ≤ m)
    (horizon : t=0 ∨ m ≤ (q+1)*rothNumberNat m+t) :
    (m-rothNumberNat m)*rothNumberNat t ≤ (q*rothNumberNat m+t)*rothNumberNat m := by
  rcases horizon with rfl|large
  · simp
  · rw [Nat.add_mul,one_mul] at large
    exact Nat.mul_le_mul (by omega) (rothNumberNat.mono rem)

end Erdos142ShortfallAudit
#print axioms Erdos142ShortfallAudit.block_upper
#print axioms Erdos142ShortfallAudit.dominated
#print axioms Erdos142ShortfallAudit.cost_of_horizon
