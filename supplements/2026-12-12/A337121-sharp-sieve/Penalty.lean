import PrimeProduct
namespace A337121Sieve
open Finset Real

noncomputable def penalty (h : ℕ) := ∏ q ∈ h.primeFactors,(base q)⁻¹^3

theorem base_inv_one {q : ℕ} (h : q.Prime) : 1≤(base q)⁻¹ := by
  rw [le_inv_comm₀ (by norm_num) (base_pos h),inv_one]
  exact base_le _

theorem reciprocal_exp {q : ℕ} (pq : q.Prime) : (base q)⁻¹ ≤ exp (2/q) := by
  have two : (2:ℝ)≤q := by exact_mod_cast pq.two_le
  have qpos : (0:ℝ)<q := by linarith
  have diff : (0:ℝ)<q-1 := by linarith
  have identity : (base q)⁻¹=1+1/((q:ℝ)-1) := by
    unfold base; field_simp [qpos.ne',diff.ne'] <;> ring
  rw [identity]
  apply le_trans _ (Real.add_one_le_exp _)
  have := (div_le_div_iff₀ diff qpos).mpr (show (1:ℝ)*q ≤ 2*(q-1) by linarith)
  linarith

theorem factor_count (h : ℕ) (hp : 0<h) : (h.primeFactors.card:ℝ)*log 2 ≤ log h := by
  have nat : 2^h.primeFactors.card ≤ h := by
    rw [← prod_const]
    apply le_trans (Finset.prod_le_prod' (fun q hq => (Nat.prime_of_mem_primeFactors hq).two_le))
    exact Nat.le_of_dvd hp (Nat.prod_primeFactors_dvd _)
  have le : (2:ℝ)^h.primeFactors.card ≤ h := by exact_mod_cast nat
  simpa only [Real.log_pow] using Real.log_le_log (by positivity) le

theorem penalty_cutoff {h Y : ℕ} (hp : 0<h) (yp : 2≤Y) (cut : log h≤Y) :
    penalty h ≤ ((primeProd Y)⁻¹)^3 * exp (6/log 2) := by
  classical
  let L := h.primeFactors.filter fun q => q≤Y
  let U := h.primeFactors.filter fun q => ¬q≤Y
  have small : (∏ q ∈ L,(base q)⁻¹^3) ≤ (primeProd Y)⁻¹^3 := by
    rw [primeProd,←prod_inv_distrib,←prod_pow]
    apply prod_le_prod_of_subset_of_one_le
    · intro q hq
      exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hq).2,Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1⟩
    · intro q hq
      exact pow_nonneg (inv_nonneg.mpr (base_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).le) _
    · intro q hq _
      exact one_le_pow₀ (base_inv_one (Nat.mem_primesLE.mp hq).2)
  have large : (∏ q ∈ U,(base q)⁻¹^3) ≤ exp (6/log 2) := by
    have py : (0:ℝ)<Y := by exact_mod_cast (show 0<Y by omega)
    have term (q) (hq : q∈U) : (base q)⁻¹^3 ≤ exp (6/Y) := by
      have qp := Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
      have qy : (Y:ℝ)≤q := by exact_mod_cast (show Y≤q by have := (mem_filter.mp hq).2; omega)
      have bound := pow_le_pow_left₀ (inv_nonneg.mpr (base_pos qp).le) (reciprocal_exp qp) 3
      apply bound.trans
      rw [←Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) py qy
      norm_num
      calc 3*(2/(q:ℝ)) ≤ 3*(2/(Y:ℝ)) := by linarith
           _ = _ := by ring
    have l := Finset.prod_le_prod (fun q hq => pow_nonneg (inv_nonneg.mpr (base_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).le) _) term
    apply l.trans
    rw [prod_const,←Real.exp_nat_mul,Real.exp_le_exp]
    have cc : (U.card:ℝ)≤h.primeFactors.card := by exact_mod_cast card_le_card (filter_subset _ _)
    have two := Real.log_pos (by norm_num : (1:ℝ)<2)
    have l2 := (mul_le_mul_of_nonneg_right cc two.le).trans ((factor_count _ hp).trans cut)
    rw [le_div_iff₀ two]
    have eq : U.card*(6/(Y:ℝ))*log 2 = 6*((U.card:ℝ)*log 2)/Y := by ring
    rw [eq,div_le_iff₀ py]
    linarith
  have sp := prod_filter_mul_prod_filter_not h.primeFactors (fun q => q≤Y) (fun q => (base q)⁻¹^3)
  exact sp.symm.le.trans (mul_le_mul small large (prod_nonneg fun q hq =>
    pow_nonneg (inv_nonneg.mpr (base_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).le) _) (by
      have : 0<primeProd Y := prod_pos fun q hq => base_pos (Nat.mem_primesLE.mp hq).2
      positivity))

end A337121Sieve
