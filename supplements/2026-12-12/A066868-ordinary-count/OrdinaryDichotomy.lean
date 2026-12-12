import TranslateCounts

namespace OrdinaryPrimeCounts
open Finset Filter Topology SafeDensity SafeWindows
open scoped Classical

private theorem hit_card (a m N : ℕ) (I : Finset ℕ) :
    (hits a m I N).card = ∑ k ∈ I, (input (stratum a m k) N).card := by
  classical
  have eq : hits a m I N = I.biUnion (fun k => input (stratum a m k) N) := by
    ext n
    simp only [hits,input,stratum,mem_biUnion,mem_filter]
    constructor
    · rintro ⟨hl,hm,k,hk,f⟩
      exact ⟨k,hk,hl,hm,f⟩
    rintro ⟨k,hk,hl,hm,f⟩
    exact ⟨hl,hm,k,hk,f⟩
  rw [eq]
  apply card_biUnion
  intro i hi j hj ne
  apply Finset.disjoint_left.mpr
  intro n hn hjn
  have f := (mem_filter.mp hn).2.2
  have g := (mem_filter.mp hjn).2.2
  rcases ne.lt_or_gt with lt|gt
  · exact g.2.2 i f.1 lt f.2.1
  exact f.2.2 j g.1 gt g.2.1

theorem finite_strata (a m : ℕ) (hm : 0 < m) (I : Finset ℕ)
    (ok : ∀ k ∈ I, Eligible a m k) :
    Tendsto (norm (fun N => (hits a m I N).card)) atTop (𝓝 ((I.card:ℝ)*(m.totient:ℝ)⁻¹)) := by
  classical
  have h := tendsto_finsetSum I (fun k hk => first_count a m k hm (ok k hk))
  simp only [sum_const,nsmul_eq_mul] at h
  apply h.congr'
  filter_upwards with N
  simp only [norm,hit_card,Nat.cast_sum,← sum_div,← sum_mul]

private theorem contained (a m N : ℕ) (I : Finset ℕ) : hits a m I N ⊆ solved a m N := by
  intro n hn
  obtain ⟨hl,mod,k,_,hk⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hl,mod,fun bad => bad k hk.1 hk.2.1⟩

/-- Exact ordinary prime-scale asymptotic when the eligible indices form I. -/
theorem finite_eligible (a m : ℕ) (hm : 0 < m) (I : Finset ℕ)
    (all : ∀ k, k ∈ I ↔ Eligible a m k) :
    Tendsto (norm (fun N => (solved a m N).card)) atTop (𝓝 ((I.card:ℝ)*(m.totient:ℝ)⁻¹)) := by
  have h := finite_strata a m hm I fun k hk => (all k).mp hk
  have up := h.add (logOver.const_mul (m:ℝ))
  rw [mul_zero,add_zero] at up
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' h up
  · filter_upwards [eventually_ge_atTop 1] with N hn
    unfold norm
    rw [mul_div_assoc,mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (contained a m N I))
      (div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Nat.cast_nonneg N))
  filter_upwards [eventually_ge_atTop 1] with N hn
  have inc : solved a m N ⊆ hits a m I N ∪ Icc 1 m := by
    intro n h
    obtain ⟨hl,mod,hit⟩ := mem_filter.mp h
    by_cases sm : n ≤ m
    · exact mem_union.mpr (Or.inr (mem_Icc.mpr ⟨(mem_Icc.mp hl).1,sm⟩))
    obtain ⟨k,hk⟩ := success_has_first n hit
    exact mem_union.mpr (Or.inl (mem_filter.mpr
      ⟨hl,mod,k,(all k).mpr (first_eligible a m n k hm (by omega) mod hk),hk⟩))
  have card := (card_le_card inc).trans (card_union_le _ _)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at card
  have le : ((solved a m N).card:ℝ) ≤ ((hits a m I N).card:ℝ)+m := by exact_mod_cast card
  have f : (0:ℝ) ≤ Real.log N/N :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Nat.cast_nonneg N)
  simpa only [Pi.add_apply,norm,mul_div_assoc,add_mul] using mul_le_mul_of_nonneg_right le f

/-- Infinitely many eligible indices force divergence on every sufficiently large endpoint. -/
theorem unbounded_eligible (a m : ℕ) (hm : 0 < m) (many : UnboundedIndices a m) :
    Tendsto (norm (fun N => (solved a m N).card)) atTop atTop := by
  classical
  have sets (r : ℕ) : ∃ I : Finset ℕ, I.card=r ∧ ∀ k ∈ I, Eligible a m k := by
    induction r with
    | zero => exact ⟨∅,by simp⟩
    | succ r ih =>
      obtain ⟨I,card,ok⟩ := ih
      obtain ⟨k,gt,hk⟩ := many (I.sup id)
      have ne : k ∉ I := fun h => gt.not_ge (le_sup (f:=id) h)
      refine ⟨insert k I,by simp [ne,card],?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact hk
      exact ok _ hi
  apply tendsto_atTop.mpr
  intro C
  obtain ⟨r,gt⟩ := exists_nat_gt (C*m.totient)
  obtain ⟨I,card,ok⟩ := sets r
  have large : C < (I.card:ℝ)*(m.totient:ℝ)⁻¹ := by
    rw [card,← div_eq_mul_inv]
    exact (lt_div_iff₀ (by exact_mod_cast Nat.totient_pos.mpr hm)).mpr gt
  filter_upwards [(finite_strata a m hm I ok).eventually_const_lt large,eventually_ge_atTop 1] with N h hn
  apply h.le.trans
  unfold norm
  rw [mul_div_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card (contained a m N I))
    (div_nonneg (Real.log_nonneg (by exact_mod_cast hn)) (Nat.cast_nonneg N))

end OrdinaryPrimeCounts
#print axioms OrdinaryPrimeCounts.finite_eligible
#print axioms OrdinaryPrimeCounts.unbounded_eligible
