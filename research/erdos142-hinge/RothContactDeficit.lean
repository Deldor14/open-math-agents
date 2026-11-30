import RothContactUpper

namespace Erdos142ContactCount

open Finset

private theorem rank_positive {m : ℕ} (hm : 0 < m) : (0 : ℝ) < rothNumberNat m := by
  have free : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  have one : 1 ≤ rothNumberNat m := by
    apply free.le_rothNumberNat
    · intro x hx; simp only [mem_singleton] at hx; omega
    · simp
  exact_mod_cast (show 0 < rothNumberNat m by omega)

/-- Cover the suffix after s by blocks of length m. -/
private theorem suffix_cover (s N m : ℕ) (hs : s ≤ N) (hm : 0 < m) :
    (m : ℝ) * rothNumberNat N + (s : ℝ) * rothNumberNat m ≤
    (m : ℝ) * rothNumberNat s + ((N : ℝ) + m) * rothNumberNat m := by
  suffices h : m * rothNumberNat N + s * rothNumberNat m ≤
      m * rothNumberNat s + (N+m)*rothNumberNat m by exact_mod_cast h
  induction N using Nat.strong_induction_on with
  | h N ih =>
    by_cases small : N < s+m
    · have up := (rothNumberNat.mono small.le).trans (rothNumberNat_add_le s m)
      have mul := Nat.mul_le_mul_left m up
      have part := Nat.mul_le_mul_right (rothNumberNat m) hs
      nlinarith only [mul, part]
    · have cut : N-m+m=N := by omega
      have prev := ih (N-m) (by omega) (by omega)
      have up := rothNumberNat_add_le (N-m) m
      rw [cut] at up
      have mul := Nat.mul_le_mul_left m up
      have align := congrArg (fun x => x*rothNumberNat m) cut
      nlinarith only [mul, prev, align]

private theorem last_contact (N : ℕ) :
    ∃ s ≤ N, (s=0 ∨ Contact s) ∧ hits 0 s=hits 0 N := by
  classical
  induction N with
  | zero => exact ⟨0, le_rfl, Or.inl rfl, rfl⟩
  | succ N ih =>
    by_cases hit : Contact (N+1)
    · exact ⟨N+1, le_rfl, Or.inr hit, rfl⟩
    · obtain ⟨s,le,cond,count⟩ := ih
      refine ⟨s,by omega,cond,?_⟩
      have interval : Ioc 0 (N+1) = insert (N+1) (Ioc 0 N) := by ext x; simp; omega
      simpa [hits,interval,filter_insert,hit] using count

/-- Pay for the initial m-1 sites and for the last record separately. -/
private theorem split_count (m s : ℕ) :
    hits 0 (s+1) ≤ m + hits m s + 1 := by
  classical
  let middle := (Ioc m s).filter Contact
  have incl : (Ioc 0 (s+1)).filter Contact ⊆ insert (s+1) (Ioc 0 m ∪ middle) := by
    intro x hx
    obtain ⟨h,rec⟩ := mem_filter.mp hx
    obtain ⟨pos,hi⟩ := mem_Ioc.mp h
    by_cases last : x=s+1
    · simp [last]
    · apply mem_insert_of_mem
      by_cases early : x ≤ m
      · exact mem_union_left _ (mem_Ioc.mpr ⟨pos,early⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,by omega⟩,rec⟩)
  have h := (card_le_card incl).trans (card_insert_le _ _)
  have union := card_union_le (Ioc 0 m) middle
  simpa [hits,middle] using h.trans (Nat.add_le_add_right union 1)

/-- For any two lengths m,N, the total number of record-density lengths
through N is bounded using only their ranks. The running maximum cancels. -/
theorem prefix_rank_deficit (N m : ℕ) (hm : 0 < m) :
    (hits 0 N : ℝ) + (m : ℝ) * rothNumberNat N / rothNumberNat m ≤
      (N : ℝ) + 2*m + rothNumberNat N := by
  classical
  have rp := rank_positive hm
  obtain ⟨s,le,state,count⟩ := last_contact N
  rw [← count]
  by_cases early : s < m
  · have size : hits 0 s ≤ s := by
      simpa [hits] using (card_le_card (filter_subset Contact (Ioc 0 s)))
    have initial : (hits 0 s : ℝ) ≤ m := by exact_mod_cast size.trans early.le
    have tail := suffix_cover 0 N m (by omega) hm
    simp only [Nat.cast_zero,zero_mul,add_zero,rothNumberNat_zero,mul_zero,zero_add] at tail
    have loss := (div_le_iff₀ rp).mpr tail
    linarith [Nat.cast_nonneg (α:=ℝ) (rothNumberNat N)]
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
    obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show s ≠ 0 by omega)
    have hit := state.resolve_left (by omega)
    have flat := upper_contact_window j t (t+1) (by omega) le_rfl
    have rt := rank_positive (show 0 < t+1 by omega)
    have ismax := (eq_div_iff rt.ne').mp hit.2
    have low : ((j+1 : ℕ) : ℝ) / rothNumberNat (j+1) ≤ height (j+1) :=
      le_max_right _ _
    have lower := mul_le_mul_of_nonneg_left low (Nat.cast_nonneg (α:=ℝ) (rothNumberNat (t+1)))
    have split : (hits 0 (t+1) : ℝ) ≤ (j:ℝ)+hits j t+1 := by exact_mod_cast split_count j t
    have rs : (rothNumberNat (t+1):ℝ) ≤ rothNumberNat N := by exact_mod_cast rothNumberNat.mono le
    have tail := suffix_cover (t+1) N (j+1) le (by omega)
    have transport : ((j+1:ℕ):ℝ) * rothNumberNat N / rothNumberNat (j+1) + (t+1:ℕ) ≤
        (rothNumberNat (t+1):ℝ) * (((j+1:ℕ):ℝ) / rothNumberNat (j+1)) + (N+(j+1:ℕ):ℝ) := by
      apply (mul_le_mul_iff_of_pos_right rp).mp
      field_simp [ne_of_gt rp]
      linarith only [tail]
    simp only [Nat.succ_eq_add_one] at ismax ⊢
    push_cast at ismax lower transport ⊢
    nlinarith only [flat,ismax,lower,split,rs,transport,Nat.cast_nonneg (α:=ℝ) (rothNumberNat (j+1))]

end Erdos142ContactCount

#print axioms Erdos142ContactCount.prefix_rank_deficit
