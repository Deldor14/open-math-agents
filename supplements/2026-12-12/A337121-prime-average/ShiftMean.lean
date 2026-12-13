import WeightMean
import DivisiblePrimes
import Envelope

namespace A337121Sieve
open Finset Real

private lemma prime_product_pos {S : Finset ℕ} (pr : ∀ q ∈ S, q.Prime) :
    0 < modProd S := prod_pos fun q hq => (pr q hq).pos

private lemma coefficient_product {S : Finset ℕ} (pr : ∀ q ∈ S, q.Prime) :
    coeff 14 (modProd S) = ∏ q ∈ S,(14:ℝ)/q := by
  rw [coeff,modProd,Nat.primeFactors_prod pr,Nat.cast_prod,prod_div_distrib,prod_const]

private lemma coefficient_totient {S : Finset ℕ} (pr : ∀ q ∈ S, q.Prime) :
    coeff 14 (modProd S) / ((modProd S).totient:ℝ) ≤ ∏ q ∈ S,(28:ℝ)/q^2 := by
  have pos := prime_product_pos pr
  have phi : (modProd S).totient = ∏ q ∈ S, (q-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,modProd,Nat.primeFactors_prod pr,Nat.div_self (show 0<(∏ q ∈ S,q) from pos),one_mul]
  rw [coefficient_product pr,phi,Nat.cast_prod,←prod_div_distrib]
  apply prod_le_prod
  · intro q hq; positivity
  intro q hq
  have h := (pr q hq).two_le
  have r : (2:ℝ) ≤ q := by exact_mod_cast h
  rw [Nat.cast_sub (by omega : 1≤q),Nat.cast_one]
  rw [div_le_div_iff₀ (by linarith : 0 < (q:ℝ)-1) (by positivity)]
  have qp : (q:ℝ)≠0 := by linarith
  field_simp [qp]
  linarith

private lemma support_mass (N : ℕ) :
    (∏ q ∈ N.primesLE, (1+14/(q:ℝ))) ≤ ((primeProd N)⁻¹)^14 := by
  rw [primeProd,←prod_inv_distrib,←prod_pow]
  apply prod_le_prod (fun q _ => by positivity)
  intro q hq
  have qp := (Nat.mem_primesLE.mp hq).2
  have x : (0:ℝ)<q := by exact_mod_cast qp.pos
  have y := base_pos qp
  have step : 1+1/(q:ℝ) ≤ (base q)⁻¹ := by
    rw [inv_eq_one_div,le_div_iff₀ y]
    unfold base
    nlinarith only [sq_nonneg (1/(q:ℝ))]
  have b := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/(q:ℝ) by linarith [one_div_pos.mpr x]) 14
  norm_num at b
  apply le_trans ?_ (pow_le_pow_left₀ (by positivity) step 14)
  simpa only [div_eq_mul_inv,one_mul] using b

theorem shifted_mean : ∃ U : ℕ, ∀ {a X : ℕ}, U ≤ X →
    (∑ m ∈ X.primesLE, divisorWeight 14 (a+m)) ≤
      9*(X:ℝ)/log X*exp 28 + (sqrt X+1)*((primeProd (a+X))⁻¹)^14 := by
  classical
  obtain ⟨U,hu⟩ := uniform_prime_count
  refine ⟨max U 2,?_⟩
  intro a X hX
  have logpos : 0<log X := log_pos (by exact_mod_cast (show 1<X by omega))
  let N := a+X
  have expand (m) (hm : m∈X.primesLE) := all_divisors (14:ℝ)
    (n:=a+m) (N:=N) (mem_Icc.mpr ⟨by have := (Nat.mem_primesLE.mp hm).2.pos;omega,
      Nat.add_le_add_left (Nat.mem_primesLE.mp hm).1 a⟩)
  rw [sum_congr rfl expand,sum_comm]
  have term (S) (hs : S ∈ N.primesLE.powerset) :
      (∑ m ∈ X.primesLE, if modProd S ∣ a+m then coeff 14 (modProd S) else 0) ≤
      9*(X:ℝ)/log X*(∏ q ∈ S,(28:ℝ)/q^2) +
      (sqrt X+1)*(∏ q ∈ S,(14:ℝ)/q) := by
    have pr (q) (hq : q∈S) := (Nat.mem_primesLE.mp (mem_powerset.mp hs hq)).2
    let d := modProd S
    have dp : 0<d := prime_product_pos pr
    have cp : 0≤coeff 14 d := by unfold coeff; positivity
    rw [←sum_filter,sum_const,nsmul_eq_mul]
    change ((divisiblePrimes a X d).card:ℝ)*coeff 14 d ≤ _
    by_cases small : d*d ≤ X
    · have h := hu (a:=a) (by omega : U≤X) dp small
      have ph : 0<(d.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr dp
      have h' : ((divisiblePrimes a X d).card:ℝ) ≤ 9*(X:ℝ)/log X / d.totient := by
        apply (le_div_iff₀ ph).mpr
        exact (le_div_iff₀ logpos).mpr h
      apply le_add_of_le_of_nonneg ?_ (by positivity)
      calc _ ≤ (9*(X:ℝ)/log X/d.totient)*coeff 14 d := by gcongr
           _ = (9*(X:ℝ)/log X)*(coeff 14 d/d.totient) := by ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (coefficient_totient pr) (by positivity)
    · have h := trivial_count a X d dp
      have dr : (0:ℝ)<d := by exact_mod_cast dp
      have hd : (X:ℝ)<(d:ℝ)^2 := by exact_mod_cast (show X<d^2 by simpa [pow_two] using Nat.lt_of_not_ge small)
      have hd' : sqrt X ≤ d := by nlinarith only [hd,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) X),dr,Real.sqrt_nonneg (X:ℝ),sq_nonneg ((d:ℝ)-sqrt X)]
      have div : (X:ℝ)/d ≤ sqrt X := (div_le_iff₀ dr).mpr (by
        nlinarith only [mul_le_mul_of_nonneg_left hd' (Real.sqrt_nonneg (X:ℝ)),Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) X)])
      have cnt : ((divisiblePrimes a X d).card:ℝ) ≤ sqrt X+1 := by
        have hc : ((divisiblePrimes a X d).card:ℝ) ≤ ((X/d+1:ℕ):ℝ) := by exact_mod_cast h
        push_cast at hc
        linarith only [hc,div,Nat.cast_div_le (α:=ℝ) (m:=X) (n:=d)]
      apply le_add_of_nonneg_of_le (by positivity)
      rw [←coefficient_product pr]
      exact mul_le_mul_of_nonneg_right cnt cp
  have bound := sum_le_sum term
  rw [sum_add_distrib,←mul_sum,←mul_sum,←prod_one_add,←prod_one_add] at bound
  exact bound.trans (add_le_add (mul_le_mul_of_nonneg_left (square_product (by norm_num : (0:ℝ)≤28) N) (by positivity))
    (mul_le_mul_of_nonneg_left (support_mass N) (by positivity)))
end A337121Sieve
