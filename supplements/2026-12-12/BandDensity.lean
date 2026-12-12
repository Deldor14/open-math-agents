import BandShift
import PowerGrowth

namespace SafeMoments
open SafeDensity SafeDichotomy SafeWindows Real Filter Topology MeasureTheory Finset
open scoped Classical ENNReal

noncomputable def indexWindow (a m k : ℕ) (b : ℝ) (T : ℕ) :=
  ∑ n ∈ inputs a m k b T, (n:ℝ)⁻¹

noncomputable def solvedWindow (a m : ℕ) (b : ℝ) (T : ℕ) :=
  ∑ n ∈ solved a m T with (T:ℝ)^b < (Nat.cast n:ℝ), (n:ℝ)⁻¹

theorem single_window (a m k : ℕ) (hm : 0 < m) (ok : Eligible a m k)
    {b : ℝ} (bp : 0 < b) (b1 : b < 1) :
    Tendsto (indexWindow a m k b) atTop (𝓝 ((m.totient:ℝ)⁻¹*(-Real.log b))) := by
  let c := S k
  let g := mark a m k c
  have pos (q : ℕ) : 0 ≤ g q := by unfold g mark;split <;> norm_num
  have le (q : ℕ) : g q ≤ 1 := by unfold g mark;split <;> norm_num
  have zero (q : ℕ) (h : q ≤ c) : g q = 0 := by simp [g,mark,not_lt.mpr h]
  have first : Residue (firstWeight a m k) (m.totient:ℝ)⁻¹ := by
    cases k with
    | zero =>
      obtain ⟨_,_,_,lo,_⟩ := ok 0
      omega
    | succ j =>
      obtain ⟨cp,hj⟩ := (SafeWindows.first_iff a m j hm).mp ok
      exact first_residue _ _ _ hm cp hj
  have res : Residue (fun q => g q*Real.log q) (m.totient:ℝ)⁻¹ := by
    apply (first.sub (finite_part (firstWeight a m k) c)).replace
    · intro q
      by_cases small : q ≤ c
      · simp [g,mark,small,not_lt.mpr small]
      have big := lt_of_not_ge small
      have low : S k ≤ q := big.le
      unfold g
      rw [if_neg small,sub_zero,firstWeight,mark]
      by_cases h : (q-S k) ≡ a [MOD m] ∧ First (q-S k) k
      · have p := h.2.2.1
        rw [Nat.sub_add_cancel low] at p
        rw [if_pos ⟨low,h⟩,if_pos ⟨big,h⟩,primeLog,if_pos p,one_mul]
      rw [if_neg (fun e => h e.2),if_neg (fun e => h e.2),zero_mul]
    simp
  apply (window_limit pos le res (by positivity) c (zero c le_rfl) bp b1).congr'
  filter_upwards with T
  unfold windowSum indexWindow inputs
  rw [sum_filter,sum_filter]
  apply sum_congr rfl
  intro n hn
  have np : 0 < n := (mem_Icc.mp hn).1
  unfold g mark
  simp only [c,Nat.lt_add_right_iff_pos,Nat.add_sub_cancel_left,np,true_and]
  by_cases small : (T:ℝ)^b < (n:ℝ)
  · rw [if_pos small]
    simp [small,ite_div,one_div]
  simp [small]

theorem finite_windows (a m : ℕ) (hm : 0 < m) (I : Finset ℕ) (ok : ∀ k ∈ I, Eligible a m k)
    {b : ℝ} (bp : 0 < b) (b1 : b < 1) :
    Tendsto (fun T => ∑ k ∈ I, indexWindow a m k b T) atTop
      (𝓝 (((I.card:ℝ)/m.totient)*(-Real.log b))) := by
  have lim := tendsto_finsetSum I (fun i hi => single_window a m i hm (ok i hi) bp b1)
  simpa only [sum_const,nsmul_eq_mul,div_eq_mul_inv,mul_assoc] using lim

theorem compare_windows (a m T : ℕ) (b : ℝ) (I : Finset ℕ) :
    (∑ k ∈ I, indexWindow a m k b T) ≤ solvedWindow a m b T ∧
    ((∀ n : ℕ, (T:ℝ)^b < (n:ℝ) → n ≡ a [MOD m] → ∀ k, First n k → k ∈ I) →
      (∑ k ∈ I, indexWindow a m k b T) = solvedWindow a m b T) := by
  let A := (solved a m T).filter fun n => (T:ℝ)^b < (Nat.cast n:ℝ)
  let B := A.filter fun n => ∃ k ∈ I, First n k
  have eq : (∑ k ∈ I, indexWindow a m k b T) = ∑ n ∈ B, (n:ℝ)⁻¹ := by
    unfold B A solved
    simp only [indexWindow,inputs,filter_filter,sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro n _
    by_cases yes : (T:ℝ)^b < (n:ℝ) ∧ n ≡ a [MOD m] ∧ ∃ k ∈ I, First n k
    · obtain ⟨gt,mod,k,hk,first⟩ := yes
      have hit : ¬ Bad n := fun bad => bad k first.1 first.2.1
      rw [sum_eq_single_of_mem k hk,if_pos ⟨gt,mod,first⟩]
      · simp [mod,hit,gt,show ∃ k ∈ I, First n k from ⟨k,hk,first⟩]
      intro i hi ne
      apply if_neg
      rintro ⟨_,_,f⟩
      rcases lt_or_gt_of_ne ne with lt|gt
      · exact first.2.2 i f.1 lt f.2.1
      exact f.2.2 k first.1 gt first.2.1
    rw [if_neg (fun h => yes ⟨h.1.2,h.1.1.1,h.2⟩)]
    exact sum_eq_zero fun k hk => if_neg (fun h => yes ⟨h.1,h.2.1,k,hk,h.2.2⟩)
  rw [eq]
  constructor
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ A) (fun _ _ _ => by positivity)
  intro all
  have full : B = A := by
    apply filter_true_of_mem
    intro n hn
    obtain ⟨sol,gt⟩ := mem_filter.mp hn
    obtain ⟨_,mod,hit⟩ := mem_filter.mp sol
    obtain ⟨k,hk⟩ := success_has_first n hit
    exact ⟨k,all n gt mod k hk,hk⟩
  rw [full]
  rfl

theorem finite_density (a m : ℕ) (hm : 0 < m) (I : Finset ℕ) (ok : ∀ k, k ∈ I ↔ Eligible a m k)
    {b : ℝ} (bp : 0 < b) (b1 : b < 1) :
    Tendsto (solvedWindow a m b) atTop (𝓝 (((I.card:ℝ)/m.totient)*(-Real.log b))) := by
  apply (finite_windows a m hm I (fun k hk => (ok k).mp hk) bp b1).congr'
  have tg := (tendsto_rpow_atTop bp).comp tendsto_natCast_atTop_atTop
  filter_upwards [tg.eventually (eventually_gt_atTop (m:ℝ))] with T ht
  apply (compare_windows a m T b I).2
  intro n gt mod k first
  exact (ok k).mpr (first_eligible a m n k hm (by exact_mod_cast ht.trans gt) mod first)

end SafeMoments
#print axioms SafeMoments.single_window
#print axioms SafeMoments.finite_density

namespace SafeMoments
open SafeDensity SafeDichotomy SafeWindows Real Filter Topology MeasureTheory Finset
open scoped Classical ENNReal

theorem unbounded_density (a m : ℕ) (hm : 0 < m) (large : UnboundedIndices a m)
    {b : ℝ} (bp : 0 < b) (b1 : b < 1) :
    Tendsto (solvedWindow a m b) atTop atTop := by
  have indices (N : ℕ) : ∃ I : Finset ℕ, I.card=N ∧ ∀ i ∈ I, Eligible a m i := by
    induction N with
    | zero => exact ⟨∅,by simp⟩
    | succ N ih =>
      obtain ⟨I,card,ok⟩ := ih
      obtain ⟨k,le,h⟩ := large (I.sup id)
      have ne : k ∉ I := fun mem => le.not_ge (le_sup (f:=id) mem)
      refine ⟨insert k I,by rw [card_insert_of_notMem ne,card],?_⟩
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact h
      exact ok _ hi
  apply tendsto_atTop.2
  intro d
  have lp := neg_pos.mpr (Real.log_neg bp b1)
  have phi : 0 < (m.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  obtain ⟨N,gt⟩ := exists_nat_gt (d/(-Real.log b)*m.totient)
  obtain ⟨I,e,ok⟩ := indices N
  have lo : d < ((I.card:ℝ)/m.totient)*(-Real.log b) := by
    rw [e,← div_lt_iff₀ lp,lt_div_iff₀ phi]
    exact gt
  filter_upwards [(finite_windows a m hm I ok bp b1).eventually (lt_mem_nhds lo)] with T ht
  exact le_trans (le_of_lt ht) (compare_windows a m T b I).1

theorem full_window_density (a m : ℕ) (hm : 0 < m) {b : ℝ} (bp : 0 < b) (b1 : b < 1) :
    Tendsto (fun T => ENNReal.ofReal (solvedWindow a m b T)) atTop
      (𝓝 ((({k | Eligible a m k}.encard : ℝ≥0∞)/(m.totient : ℝ≥0∞))*ENNReal.ofReal (-Real.log b))) := by
  rcases Set.finite_or_infinite {k | Eligible a m k} with h|h
  · have eq := finite_density a m hm h.toFinset (fun k => h.mem_toFinset) bp b1
    have pos : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
    have nn : (0:ℝ) ≤ (h.toFinset.card:ℝ)/m.totient := by positivity
    simpa [-mul_neg,h.encard_eq_coe_toFinset_card,ENNReal.ofReal_mul nn,ENNReal.ofReal_div_of_pos pos]
      using ENNReal.tendsto_ofReal eq
  have large : UnboundedIndices a m := by
    intro L
    by_contra! no
    apply h
    apply (Set.finite_Iic L).subset
    exact fun k hk => le_of_not_gt fun gt => no k gt hk
  have nz := (ENNReal.ofReal_pos.mpr (neg_pos.mpr (Real.log_neg bp b1))).ne'
  rw [Set.encard_eq_top_iff.mpr h,ENat.toENNReal_top,ENNReal.top_div_of_ne_top
    (ENNReal.natCast_ne_top _),ENNReal.top_mul nz]
  exact ENNReal.tendsto_ofReal_atTop.comp (unbounded_density a m hm large bp b1)

end SafeMoments
#print axioms SafeMoments.full_window_density
