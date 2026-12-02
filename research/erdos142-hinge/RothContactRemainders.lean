import RothShortfallAudit

open Finset Erdos142ContactCount

namespace Erdos142ContactRemainders

noncomputable section
local instance : DecidablePred Contact := fun _ => Classical.propDecidable _

private theorem rank_pos (n : ℕ) (hn : 0 < n) : 0 < rothNumberNat n := by
  have f : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  have one : 1 ≤ rothNumberNat n := by
    apply f.le_rothNumberNat
    · intro x hx; simp only [mem_singleton] at hx; omega
    · simp
  omega

private theorem record_slope {m n : ℕ} (hm : 0 < m) (mn : m ≤ n) (hit : Contact n) :
    m * rothNumberNat n ≤ n * rothNumberNat m := by
  have mono : Monotone height := monotone_nat_of_le_succ (fun i => le_max_left _ _)
  have bench : (m : ℝ) / rothNumberNat m ≤ height m := by
    cases m with
    | zero => omega
    | succ i => exact le_max_right _ _
  have cmp := bench.trans (mono mn)
  rw [hit.2] at cmp
  have h := (div_le_div_iff₀ (by exact_mod_cast rank_pos m hm)
    (by exact_mod_cast rank_pos n hit.1)).mp cmp
  exact_mod_cast h

private theorem transport {m n N u : ℕ} (le : n ≤ N)
    (start : m*rothNumberNat n ≤ (n+u)*rothNumberNat m) :
    m * rothNumberNat N + ((N-n)%m) * rothNumberNat m ≤
      (N+u) * rothNumberNat m + m * rothNumberNat ((N-n)%m) := by
  let k := (N-n)/m
  let s := (N-n)%m
  have part : n+k*m+s=N := by
    have h := Nat.mod_add_div (N-n) m
    rw [Nat.mul_comm m] at h
    dsimp [k,s]; omega
  have cover := Erdos142ShortfallAudit.block_upper n k m s
  rw [part] at cover
  change m * rothNumberNat N + s * rothNumberNat m ≤
    (N+u) * rothNumberNat m + m * rothNumberNat s
  calc
    _ ≤ m * (rothNumberNat n+k*rothNumberNat m+rothNumberNat s)+s*rothNumberNat m :=
      Nat.add_le_add_right (Nat.mul_le_mul_left m cover) _
    _ = m*rothNumberNat n+(k*m+s)*rothNumberNat m+m*rothNumberNat s := by ring
    _ ≤ (n+u)*rothNumberNat m+(k*m+s)*rothNumberNat m+m*rothNumberNat s := by omega
    _ = (N+u)*rothNumberNat m+m*rothNumberNat s := by rw [← part]; ring

/-- Every record restricts the endpoint rank via the residue of the suffix. -/
theorem residue_bound {m n N : ℕ} (hm : 0 < m) (mn : m ≤ n) (le : n ≤ N)
    (hit : Contact n) :
    m * rothNumberNat N + ((N-n)%m) * rothNumberNat m ≤
      N * rothNumberNat m + m * rothNumberNat ((N-n)%m) := by
  simpa using transport (u := 0) le (by simpa using record_slope hm mn hit)

/-- One endpoint construction forces all prescribed small absolute
midpoint defects in every maximizer at the indicated earlier length. -/
theorem defects_of_residue {m n N H b : ℕ} (hm : 0 < m) (mn : m ≤ n) (le : n ≤ N)
    (lb : b ≤ rothNumberNat N)
    (margin : (N+(H-1))*rothNumberNat m + m*rothNumberNat ((N-n)%m) <
      m*b + ((N-n)%m)*rothNumberNat m) : Erdos142DefectFrequency.AllDefects n H := by
  have strict : (n+(H-1))*rothNumberNat m < m*rothNumberNat n := by
    by_contra! h
    have last := transport le h
    have low := Nat.mul_le_mul_left m lb
    omega
  intro A fit free size h pos small
  apply Erdos142AllDefectContraction.forced_defect (by omega) pos hm (by omega) A fit free
  rw [size]
  exact lt_of_le_of_lt (Nat.mul_le_mul_right _ (show n-1+h ≤ n+(H-1) by omega)) strict

/-- A lower bound b from even a single feasible endpoint set suffices.
The enumerated window can be sparse or contiguous. -/
noncomputable def eligible (W : Finset ℕ) (m N b : ℕ) : Finset ℕ :=
  W.filter fun n => m*b+((N-n)%m)*rothNumberNat m ≤
    N*rothNumberNat m+m*rothNumberNat ((N-n)%m)

theorem count_bound (W : Finset ℕ) {m N b : ℕ} (hm : 0 < m)
    (win : ∀ n ∈ W, m ≤ n ∧ n ≤ N) (lb : b ≤ rothNumberNat N) :
    (W.filter Contact).card ≤ (eligible W m N b).card := by
  classical
  apply card_le_card
  intro n hn
  obtain ⟨mem,hit⟩ := mem_filter.mp hn
  obtain ⟨left,right⟩ := win n mem
  apply mem_filter.mpr
  exact ⟨mem,(Nat.add_le_add_right (Nat.mul_le_mul_left m lb) _).trans
    (residue_bound hm left right hit)⟩

/-- Conversely, a certified count of contacts can rule out a proposed rank. -/
theorem exclude_rank (W : Finset ℕ) {m N b L : ℕ} (hm : 0 < m)
    (win : ∀ n ∈ W, m ≤ n ∧ n ≤ N) (seen : L ≤ (W.filter Contact).card)
    (few : (eligible W m N b).card < L) : rothNumberNat N < b := by
  by_contra! h
  exact (not_lt_of_ge (seen.trans (count_bound W hm win h))) few

/-- Only the number of records in the window is supplied. Under a putative
rank of eleven, at most site 18 can be a record. -/
theorem twenty_two_count_example (r : rothNumberNat 18 = 8)
    (two : rothNumberNat 2 ≤ 2) (three : rothNumberNat 3 ≤ 2)
    (seen : 2 ≤ ((Icc 18 20).filter Contact).card) : rothNumberNat 22 ≤ 10 := by
  have cap : eligible (Icc 18 20) 18 22 11 ⊆ {18} := by
    intro n hn
    obtain ⟨mem,test⟩ := mem_filter.mp hn
    obtain ⟨left,right⟩ := mem_Icc.mp mem
    rw [r] at test
    interval_cases n
    · simp
    · norm_num only [Nat.reduceSub,Nat.reduceMod,Nat.reduceAdd,Nat.reduceMul] at test
      omega
    · norm_num only [Nat.reduceSub,Nat.reduceMod,Nat.reduceAdd,Nat.reduceMul] at test
      omega
  have few : (eligible (Icc 18 20) 18 22 11).card < 2 := by
    have c := card_le_card cap
    rw [card_singleton] at c
    exact Nat.lt_succ_of_le c
  have h := exclude_rank (Icc 18 20) (N:=22) (b:=11) (L:=2) (by decide : 0<18) (fun n hn => by
    obtain ⟨p,q⟩ := mem_Icc.mp hn
    exact ⟨p,by omega⟩) seen few
  exact Nat.le_of_lt_succ h

private theorem small_upper (n k : ℕ) (checked : ∀ A ∈ (range n).powerset,
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x+z=y+y → x=z) → A.card ≤ k) :
    rothNumberNat n ≤ k := by
  obtain ⟨A,fit,size,free⟩ := rothNumberNat_spec n
  rw [← size]
  exact checked A (mem_powerset.mpr fit) (threeAPFree_iff_eq_right.mp free)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1500000 in
/-- A single concrete set at 14 sites certifies defects at two earlier,
nonaligned horizons and two defects at the endpoint itself. -/
theorem fourteen_example :
    Erdos142DefectFrequency.AllDefects 11 1 ∧ Erdos142DefectFrequency.AllDefects 13 1 ∧
      Erdos142DefectFrequency.AllDefects 14 2 := by
  let A : Finset ℕ := {0,1,3,4,9,10,12,13}
  have f : ThreeAPFree (↑A : Set ℕ) := threeAPFree_iff_eq_right.mpr (by decide)
  have low : 8 ≤ rothNumberNat 14 := f.le_rothNumberNat A (by decide) (by decide)
  have e := small_upper 8 4 (by decide)
  have t := small_upper 3 2 (by decide)
  have o := small_upper 1 1 (by decide)
  refine ⟨defects_of_residue (m:=8) (by decide) (by decide) (by decide) low ?_,
    defects_of_residue (m:=8) (by decide) (by decide) (by decide) low ?_,
    defects_of_residue (m:=8) (by decide) (by decide) (by decide) low ?_⟩
  · norm_num only [Nat.reduceSub,Nat.reduceMod,Nat.reduceAdd,Nat.reduceMul]
    omega
  · norm_num only [Nat.reduceSub,Nat.reduceMod,Nat.reduceAdd,Nat.reduceMul]
    omega
  · norm_num only [Nat.reduceSub,Nat.reduceMod,Nat.reduceAdd,Nat.reduceMul]
    rw [rothNumberNat_zero]; omega

end
end Erdos142ContactRemainders

#print axioms Erdos142ContactRemainders.residue_bound
#print axioms Erdos142ContactRemainders.defects_of_residue
#print axioms Erdos142ContactRemainders.count_bound
#print axioms Erdos142ContactRemainders.exclude_rank
#print axioms Erdos142ContactRemainders.twenty_two_count_example
#print axioms Erdos142ContactRemainders.fourteen_example
