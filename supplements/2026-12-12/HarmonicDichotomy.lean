import FirstHarmonic
import HarmonicEquivalence

namespace SafeDensity
open Finset Filter Real Topology SafeWindows SafeDichotomy OMA.S_oeis_a066868
open scoped Classical

noncomputable def indexMass (a m k T : ℕ) :=
  ∑ n ∈ Icc 1 T with n ≡ a [MOD m] ∧ First n k, (n:ℝ)⁻¹

private theorem eq_sum (a m T : ℕ) (I : Finset ℕ) :
    ∑ k ∈ I, indexMass a m k T = ∑ n ∈ hits a m I T, (n:ℝ)⁻¹ := by
  simp only [indexMass,hits,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  by_cases yes : n ≡ a [MOD m] ∧ ∃ k ∈ I, First n k
  · rw [if_pos yes]
    obtain ⟨mod,k,hk,first⟩ := yes
    rw [sum_eq_single_of_mem k hk,if_pos ⟨mod,first⟩]
    intro i hi ne
    apply if_neg
    rintro ⟨_,f⟩
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact first.2.2 i f.1 lt f.2.1
    exact f.2.2 k first.1 gt first.2.1
  rw [if_neg yes]
  exact sum_eq_zero fun k hk => if_neg (fun h => yes ⟨h.1,k,hk,h.2⟩)

theorem indexSetLimit (a m : ℕ) (hm : 0 < m) (I : Finset ℕ) (ok : ∀ k ∈ I, Eligible a m k) :
    Tendsto (fun T : ℕ => (∑ n ∈ hits a m I T, (n:ℝ)⁻¹)/Real.log (Real.log T))
      atTop (𝓝 ((I.card:ℝ)/m.totient)) := by
  have sm := tendsto_finsetSum I (fun i hi => singleIndex a m i hm (ok i hi))
  simp only [← sum_div,sum_const,nsmul_eq_mul] at sm
  simp only [← eq_sum,indexMass]
  simpa only [div_eq_mul_inv] using sm

theorem finiteClass (a m : ℕ) (hm : 0 < m) (I : Finset ℕ) (ok : ∀ k, k ∈ I ↔ Eligible a m k) :
    Tendsto (fun T : ℕ => solvedMass a m T / Real.log (Real.log T))
      atTop (𝓝 ((I.card:ℝ)/m.totient)) := by
  let G := fun T => ∑ n ∈ hits a m I T, (n:ℝ)⁻¹
  have sub (T : ℕ) : hits a m I T ⊆ solved a m T := by
    intro n hn
    obtain ⟨mem,mod,k,_,hk,pr,_⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨mem,mod,fun bad => bad k hk pr⟩
  have extra (T : ℕ) : solved a m T \ hits a m I T ⊆ Icc 1 m := by
    intro n hn
    obtain ⟨mem,no⟩ := mem_sdiff.mp hn
    obtain ⟨le,mod,hit⟩ := mem_filter.mp mem
    refine mem_Icc.mpr ⟨(mem_Icc.mp le).1,?_⟩
    by_contra! h
    obtain ⟨k,hk⟩ := success_has_first n hit
    exact no (mem_filter.mpr ⟨le,mod,k,(ok k).mpr (first_eligible a m n k hm h mod hk),hk⟩)
  let A := ∑ n ∈ Icc 1 m, (n:ℝ)⁻¹
  have diff (T : ℕ) : solvedMass a m T - G T ≤ A := by
    unfold solvedMass G A
    rw [← sum_sdiff_eq_sub (sub T)]
    exact sum_le_sum_of_subset_of_nonneg (extra T) (fun _ _ _ => by positivity)
  have grow : Tendsto (fun T : ℕ => Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have low := indexSetLimit a m hm I (fun i hi => (ok i).mp hi)
  have tiny : Tendsto (fun T : ℕ => A/Real.log (Real.log T)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop grow
  have high := low.add tiny
  rw [add_zero] at high
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' low high
  · filter_upwards [grow.eventually (eventually_gt_atTop 0)] with T p
    exact div_le_div_of_nonneg_right
      (sum_le_sum_of_subset_of_nonneg (sub T) (fun _ _ _ => by positivity)) p.le
  filter_upwards [grow.eventually (eventually_gt_atTop 0)] with T p
  rw [← add_div]
  exact div_le_div_of_nonneg_right (sub_le_iff_le_add'.mp (diff T)) p.le

theorem safe_finite (fin : (Set.ofPred IsSafePrime).Finite) :
    Tendsto (fun T : ℕ => solvedMass 0 1 T / Real.log (Real.log T))
      atTop (𝓝 (fin.toFinset.card:ℝ)) := by
  let J := Icc 1 fin.toFinset.card
  have good (k : ℕ) : k ∈ J ↔ Eligible 0 1 k := by
    cases k with
    | zero =>
      constructor
      · intro h
        have := (mem_Icc.mp h).1
        omega
      intro h
      obtain ⟨_,_,_,lo,_⟩ := h 0
      omega
    | succ j =>
      unfold Eligible
      rw [SafeWindows.first_iff 0 1 j one_pos]
      constructor
      · intro h
        have le := (mem_Icc.mp h).2
        have pr := Nat.nth_mem_of_lt_card fin (show j < fin.toFinset.card by omega)
        exact ⟨by simp,pr.1.pos⟩
      intro h
      have l := Nat.lt_card_toFinset_of_nth_ne_zero h.2.ne' fin
      exact mem_Icc.mpr ⟨by omega,by omega⟩
  simpa [J] using finiteClass 0 1 one_pos J good

end SafeDensity
#print axioms SafeDensity.indexSetLimit
#print axioms SafeDensity.finiteClass
#print axioms SafeDensity.safe_finite
