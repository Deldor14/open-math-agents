import DivisorWeights
import Block
namespace A337121Sieve
open Finset Real

private theorem telescoping (N : ℕ) :
    (∑ n ∈ Icc 2 (N+1), (1/((n:ℝ)-1)-1/n)) = 1-1/((N:ℝ)+1) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_Icc_succ_top (show 2≤N+1+1 by omega),ih]
    push_cast
    ring

theorem square_product {C : ℝ} (cp : 0≤C) (N : ℕ) :
    (∏ q ∈ N.primesLE,(1+C/(q:ℝ)^2))≤exp C := by
  have sm : (∑ q ∈ N.primesLE,1/(q:ℝ)^2)≤1 := by
    have row (q) (hq : q∈N.primesLE) : 1/(q:ℝ)^2≤1/((q:ℝ)-1)-1/q := by
      have l : (2:ℝ)≤q := by exact_mod_cast (Nat.mem_primesLE.mp hq).2.two_le
      have a : (0:ℝ)<q := by linarith
      have b : (0:ℝ)<q-1 := by linarith
      field_simp [a.ne',b.ne']; nlinarith
    have sub : N.primesLE ⊆ Icc 2 (N+1) := fun q hq =>
      mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hq).2.two_le,Nat.le_succ_of_le (Nat.mem_primesLE.mp hq).1⟩
    have non (q) (hq : q∈Icc 2 (N+1)) (_ : q∉N.primesLE) :
        0≤1/((q:ℝ)-1)-1/q := by
      have l : (2:ℝ)≤q := by exact_mod_cast (mem_Icc.mp hq).1
      exact sub_nonneg.mpr (one_div_le_one_div_of_le (by linarith) (by linarith))
    have cap := (sum_le_sum row).trans (sum_le_sum_of_subset_of_nonneg sub non)
    rw [telescoping] at cap
    exact cap.trans (sub_le_self _ (by positivity))
  have expbound := prod_le_prod (s:=N.primesLE) (f:=fun q : ℕ => 1+C/(q:ℝ)^2) (g:=fun q : ℕ => exp (C/(q:ℝ)^2))
    (fun q _ => by positivity) (fun q _ => by linarith only [Real.add_one_le_exp (C/(q:ℝ)^2)])
  apply expbound.trans
  rw [←Real.exp_sum,Real.exp_le_exp]
  calc _ = C*(∑ q ∈ N.primesLE,1/(q:ℝ)^2) := by rw [mul_sum];apply sum_congr rfl;intros;ring
       _ ≤ C := by simpa using mul_le_mul_of_nonneg_left sm cp

lemma all_divisors (C : ℝ) {n N : ℕ} (hn : n∈Icc 1 N) :
    divisorWeight C n=∑ S ∈ N.primesLE.powerset, if modProd S∣n then coeff C (modProd S) else 0 := by
  classical
  have sub : n.primeFactors⊆N.primesLE := fun q hq => Nat.mem_primesLE.mpr
    ⟨(Nat.le_of_dvd (mem_Icc.mp hn).1 (Nat.dvd_of_mem_primeFactors hq)).trans (mem_Icc.mp hn).2,Nat.prime_of_mem_primeFactors hq⟩
  have eq : n.primeFactors.powerset = N.primesLE.powerset.filter (fun S => modProd S∣n) := by
    ext S
    constructor
    · intro h
      have incl := mem_powerset.mp h
      exact mem_filter.mpr ⟨mem_powerset.mpr (incl.trans sub),prod_primes_dvd n (fun q hq =>
        (Nat.prime_of_mem_primeFactors (incl hq)).prime) (fun q hq => Nat.dvd_of_mem_primeFactors (incl hq))⟩
    · intro h
      obtain ⟨hs,dv⟩ := mem_filter.mp h
      exact mem_powerset.mpr (fun q hq => (Nat.mem_primesLE.mp (mem_powerset.mp hs hq)).2.mem_primeFactors
        ((Finset.dvd_prod_of_mem id hq).trans dv) (by have := (mem_Icc.mp hn).1;omega))
  rw [expand_weight,eq,sum_filter]
  rfl

theorem mean_weight {C : ℝ} (cp : 0≤C) (N : ℕ) :
    (∑ n ∈ Icc 1 N,divisorWeight C n) ≤ N*exp C := by
  classical
  rw [sum_congr rfl fun n hn => all_divisors C hn,sum_comm]
  have term (S) (hs : S∈N.primesLE.powerset) :
      (∑ n ∈ Icc 1 N, if modProd S∣n then coeff C (modProd S) else 0) ≤
        (N:ℝ)*(∏ q ∈ S,C/(q:ℝ)^2) := by
    have pr (q) (hq : q∈S) := (Nat.mem_primesLE.mp (mem_powerset.mp hs hq)).2
    have cc : 0≤coeff C (modProd S) := by unfold coeff; positivity
    change (∑ n ∈ Ioc 0 N,_)≤_
    rw [←sum_filter,sum_const,nsmul_eq_mul,Nat.Ioc_filter_dvd_card_eq_div]
    have l := mul_le_mul_of_nonneg_right (Nat.cast_div_le (α:=ℝ) (m:=N) (n:=modProd S)) cc
    apply l.trans_eq
    rw [coeff,modProd,Nat.primeFactors_prod pr,Nat.cast_prod,prod_div_distrib,prod_const,prod_pow]
    ring
  have bound := sum_le_sum term
  rw [←mul_sum,←prod_one_add] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (square_product cp N) (Nat.cast_nonneg _))

end A337121Sieve
