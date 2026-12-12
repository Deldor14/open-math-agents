import PrimeProduct
namespace A337121Sieve
open Finset Real

theorem prod_pos' (W : ℕ) : 0<primeProd W :=
  prod_pos fun q hq => base_pos (Nat.mem_primesLE.mp hq).2

theorem clipped_inverse : ∃ K : ℝ, 0<K ∧ ∀ {m W : ℕ}, 0 < m → 2≤W →
    (primeProd (min m W))⁻¹ ≤ K*log (2*(m:ℝ)) := by
  obtain ⟨c,C,cp,_,bounds⟩ := product_estimate
  have two := Real.log_pos (by norm_num : (1:ℝ)<2)
  let K := max c⁻¹ (log 2)⁻¹
  refine ⟨K,lt_of_lt_of_le (inv_pos.mpr cp) (le_max_left ..),?_⟩
  intro m W mp w
  have mr : (1:ℝ)≤ m := by exact_mod_cast mp
  have loglow := Real.log_le_log (by norm_num : (0:ℝ)<2) (by linarith : (2:ℝ)≤2*m)
  by_cases sm : m=1
  · subst m
    have low : (min 1 W)=1 := min_eq_left (by omega)
    rw [low]
    have one : primeProd 1=1 := by
      have e : (1:ℕ).primesLE=∅ := by decide
      simp [primeProd,e]
    rw [one,inv_one,Nat.cast_one,mul_one]
    have b := mul_le_mul_of_nonneg_right (le_max_right c⁻¹ (log 2)⁻¹) two.le
    simpa [inv_mul_cancel₀ two.ne'] using b
  have ge : 2≤ min m W := le_min (by omega) w
  have bound := (bounds _ ge).1
  have le : (primeProd (min m W))⁻¹ ≤ c⁻¹*log ((min m W:ℕ):ℝ) := by
    rw [inv_le_iff_one_le_mul₀ (prod_pos' _)]
    calc 1 = c⁻¹*c := (inv_mul_cancel₀ cp.ne').symm
         _ ≤ c⁻¹*(primeProd (min m W)*log ((min m W:ℕ):ℝ)) := by gcongr
         _ = _ := by ring
  have low := Real.log_nonneg (show (1:ℝ)≤(min m W:ℕ) by exact_mod_cast (show 1≤ min m W by omega))
  have hi : log ((min m W:ℕ):ℝ)≤log (2*(m:ℝ)) := by
    apply Real.log_le_log (by exact_mod_cast (show 0< min m W by omega))
    have l : ((min m W:ℕ):ℝ)≤ m := by exact_mod_cast min_le_left m W
    linarith
  exact le.trans (mul_le_mul (le_max_left ..) hi low (by exact (inv_pos.mpr cp).le.trans (le_max_left ..)))

end A337121Sieve
