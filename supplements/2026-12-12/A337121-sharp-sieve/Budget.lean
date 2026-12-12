import Mass
import Mathlib.NumberTheory.PrimeCounting
namespace A337121Sieve
open Finset Real

/-- Count the contribution of the distinct small prime factors of each integer up to W. -/
theorem prime_log_budget {W : ℕ} (pos : 0<W) (T : Finset ℕ)
    (ok : ∀ q∈T, Nat.Prime q ∧ q≤W) :
    (∑ q ∈ T, log q/(q:ℝ)) ≤ 2*log W := by
  classical
  have row (n : ℕ) (hn : n∈Ioc 0 W) :
      (∑ q ∈ T, if q ∣ n then log q else 0) ≤ log W := by
    let S := T.filter fun q => q ∣ n
    have pr (q) (hq : q∈S) := (ok q (mem_filter.mp hq).1).1
    have d := prod_primes_dvd n (fun q hq => (pr q hq).prime) fun q hq => (mem_filter.mp hq).2
    have positive : 0 < ∏ q ∈ S,q := prod_pos fun q hq => (pr q hq).pos
    rw [← sum_filter]
    change (∑ q ∈ S, log q) ≤ _
    have cast : (∏ q ∈ S,(q:ℝ)) = ((∏ q ∈ S,q : ℕ):ℝ) := by rw [Nat.cast_prod]
    rw [← Real.log_prod (fun q hq => by exact_mod_cast (pr q hq).ne_zero),cast]
    apply Real.log_le_log (by exact_mod_cast positive)
    exact_mod_cast (Nat.le_of_dvd (mem_Ioc.mp hn).1 d).trans (mem_Ioc.mp hn).2
  have total := sum_le_sum row
  rw [sum_comm] at total
  have col (q : ℕ) : (∑ n ∈ Ioc 0 W, if q ∣ n then log q else 0) =
      (W/q:ℕ)*log q := by
    rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
  simp_rw [col] at total
  simp only [sum_const,Nat.card_Ioc,Nat.sub_zero,nsmul_eq_mul] at total
  have term (q) (hq : q∈T) : (W:ℝ)*(log q/q) ≤ 2*((W/q:ℕ)*log q) := by
    obtain ⟨pq,le⟩ := ok q hq
    have den : (0:ℝ)<q := by exact_mod_cast pq.pos
    have quot : 1≤W/q := Nat.div_pos le pq.pos
    have small : q ≤ q*(W/q) := Nat.le_mul_of_pos_right _ quot
    have rem := Nat.mod_lt W pq.pos
    have identity := Nat.div_add_mod W q
    have nat : W ≤ 2*(q*(W/q)) := by omega
    have real : (W:ℝ) ≤ 2*(q:ℝ)*(W/q:ℕ) := by exact_mod_cast (show W ≤ 2*q*(W/q) by nlinarith only [nat])
    have ln : 0 ≤ log q := Real.log_nonneg (by exact_mod_cast pq.one_le)
    rw [←mul_div_assoc]
    apply (div_le_iff₀ den).mpr
    nlinarith only [mul_le_mul_of_nonneg_right real ln]
  have cmp := sum_le_sum term
  rw [←mul_sum,←mul_sum] at cmp
  apply le_of_mul_le_mul_left (a:=(W:ℝ)) _ (by exact_mod_cast pos)
  nlinarith only [cmp,total]

theorem size_budget (B : ℕ → Finset ℕ) (T : Finset ℕ) {W : ℕ} (pos : 0<W)
    (ok : ∀ q∈T, Nat.Prime q ∧ q≤W ∧ (B q).card ≤ 3) :
    (∑ q ∈ T, log q * ((B q).card/(q:ℝ))) ≤ 6*log W := by
  have h := prime_log_budget pos T (fun q hq => ⟨(ok q hq).1,(ok q hq).2.1⟩)
  have terms (q) (hq : q∈T) : log q * ((B q).card/(q:ℝ)) ≤ 3*(log q/q) := by
    have posq := (ok q hq).1.pos
    have ln : 0 ≤ log q/q := div_nonneg (Real.log_nonneg (by exact_mod_cast posq)) (by positivity)
    have cap : ((B q).card:ℝ) ≤ 3 := by exact_mod_cast (ok q hq).2.2
    calc _ = ((B q).card:ℝ)*(log q/q) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right cap ln
  have sum := sum_le_sum terms
  rw [←mul_sum] at sum
  linarith

end A337121Sieve
