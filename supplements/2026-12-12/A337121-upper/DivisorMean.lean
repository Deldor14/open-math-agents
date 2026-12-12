import Mathlib

namespace A337121Upper
open Finset

/-- Count a divisor once by its multiple and once by the divisor. -/
theorem divisor_sum (p : ℕ) :
    ∑ n ∈ Icc 1 p, n.divisors.card = ∑ d ∈ Icc 1 p, p/d := by
  have row (n : ℕ) (hn : n ∈ Icc 1 p) : n.divisors = (Icc 1 p).filter (· ∣ n) := by
    ext d
    obtain ⟨pos,le⟩ := mem_Icc.mp hn
    simp only [Nat.mem_divisors,mem_filter,mem_Icc]
    exact ⟨fun ⟨dv,_⟩ => ⟨⟨Nat.pos_of_dvd_of_pos dv pos,(Nat.le_of_dvd pos dv).trans le⟩,dv⟩,
      fun ⟨_,dv⟩ => ⟨dv,by omega⟩⟩
  simp_rw [sum_congr rfl fun n hn => congrArg card (row n hn),Finset.card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  rw [← Finset.card_filter,← Nat.Ioc_filter_dvd_card_eq_div]
  congr 2

theorem divisor_mean (p : ℕ) :
    ((∑ n ∈ Icc 1 p, n.divisors.card : ℕ):ℝ) ≤ p*(1+Real.log p) := by
  rw [divisor_sum,Nat.cast_sum]
  have h := harmonic_le_one_add_log p
  rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h
  simp only [Rat.cast_inv,Rat.cast_natCast] at h
  apply le_trans _ (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg p))
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  rw [← div_eq_mul_inv]
  exact Nat.cast_div_le

end A337121Upper
