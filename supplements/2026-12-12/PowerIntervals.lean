import MomentCut
import FullDensity

namespace SafeMoments
open SafeDensity SafeDichotomy SafeWindows Real Filter Topology MeasureTheory Finset
open scoped Classical

variable {f : ℕ → ℝ} {a : ℝ}

theorem slice_limit (pos : ∀ n, 0 ≤ f n) (h : Residue f a) (ap : 0 ≤ a)
    {b : ℝ} (bp : 0 < b) (b1 : b ≤ 1) :
    Tendsto (fun T : ℕ => (∑ n ∈ Icc 1 T with (T:ℝ)^b < (Nat.cast n:ℝ), f n/(Nat.cast n:ℝ))/Real.log T)
      atTop (𝓝 (a*(1-b))) := by
  have lim := (power_limit pos h ap one_pos le_rfl).sub (power_limit pos h ap bp b1)
  rw [← mul_sub] at lim
  apply lim.congr'
  filter_upwards with T
  have eq : ((Icc 1 T).filter (fun n => (Nat.cast n:ℝ) ≤ (T:ℝ)^(1:ℝ))) = Icc 1 T := by
    refine filter_true_of_mem fun n hn => ?_
    rw [Real.rpow_one]
    exact_mod_cast (mem_Icc.mp hn).2
  rw [eq,← sub_div]
  congr 1
  simp only [sum_filter,← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by by_cases h : (Nat.cast n:ℝ) ≤ (T:ℝ)^b <;> simp [h,lt_iff_not_ge]

noncomputable def outputs (a m k : ℕ) (b : ℝ) (T : ℕ) :=
  (Icc 1 T).filter fun q => (T:ℝ)^b < (Nat.cast q:ℝ) ∧ S k ≤ q ∧
    (q-S k) ≡ a [MOD m] ∧ First (q-S k) k

theorem first_slice (a m k : ℕ) (hm : 0 < m) (ok : Eligible a m k)
    {b : ℝ} (bp : 0 < b) (b1 : b ≤ 1) :
    Tendsto (fun T : ℕ => (∑ q ∈ outputs a m k b T, Real.log q/(Nat.cast q:ℝ))/Real.log T)
      atTop (𝓝 ((m.totient:ℝ)⁻¹*(1-b))) := by
  have res : Residue (firstWeight a m k) (m.totient:ℝ)⁻¹ := by
    cases k with
    | zero =>
      obtain ⟨_,_,_,lo,_⟩ := ok 0
      omega
    | succ j =>
      obtain ⟨cp,hj⟩ := (SafeWindows.first_iff a m j hm).mp ok
      exact first_residue _ _ _ hm cp hj
  have nn (q : ℕ) : 0 ≤ firstWeight a m k q := by
    unfold firstWeight
    split
    · exact primeLog_nonneg _
    exact le_rfl
  apply (slice_limit nn res (by positivity) bp b1).congr'
  filter_upwards with T
  simp only [outputs,sum_filter]
  congr 1
  apply sum_congr rfl
  intro q hq
  unfold firstWeight
  by_cases hit : S k ≤ q ∧ (q-S k) ≡ a [MOD m] ∧ First (q-S k) k
  · have pr := hit.2.2.2.1
    rw [Nat.sub_add_cancel hit.1] at pr
    simp [hit,primeLog,pr]
  simp [hit]

end SafeMoments
#print axioms SafeMoments.first_slice
