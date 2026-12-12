import Penalty
namespace A337121Sieve
open Finset Real

noncomputable def divisorWeight (C : ℝ) (n : ℕ) := ∏ q ∈ n.primeFactors,(1+C/q)
noncomputable def coeff (C : ℝ) (d : ℕ) := C^d.primeFactors.card/(d:ℝ)

theorem weight_mono {C : ℝ} (cp : 0≤C) {m n : ℕ} (dv : m∣n) (nz : n≠0) :
    divisorWeight C m≤divisorWeight C n := by
  apply prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono dv nz)
  · intros; positivity
  · intro q hq _; linarith [div_nonneg cp (Nat.cast_nonneg q)]

theorem weight_mul {C : ℝ} (cp : 0≤C) {a b : ℕ} (ap : 0<a) (bp : 0<b) :
    divisorWeight C (a*b)≤divisorWeight C a*divisorWeight C b := by
  unfold divisorWeight; rw [Nat.primeFactors_mul ap.ne' bp.ne']
  let f := fun q : ℕ => 1+C/q
  have one (q : ℕ) : 1≤f q := by dsimp [f];linarith [div_nonneg cp (Nat.cast_nonneg q)]
  have l : (∏ q ∈ a.primeFactors ∪ b.primeFactors,f q)*(∏ q ∈ a.primeFactors ∩ b.primeFactors,f q)=
      (∏ q ∈ a.primeFactors,f q)*(∏ q ∈ b.primeFactors,f q) := Finset.prod_union_inter
  change _ ≤ (∏ q ∈ a.primeFactors, f q)*(∏ q ∈ b.primeFactors,f q)
  rw [←l]
  exact le_mul_of_one_le_right (prod_nonneg fun q _ => (one q).trans' zero_le_one)
    (one_le_prod fun q _ => one q)

theorem penalty_le_weight (n : ℕ) : penalty n≤divisorWeight 14 n := by
  apply prod_le_prod
  · intro q hq; exact pow_nonneg (inv_nonneg.mpr (base_pos (Nat.prime_of_mem_primeFactors hq)).le) _
  intro q hq
  have qp := Nat.prime_of_mem_primeFactors hq
  have qpos : (0:ℝ)<q := by exact_mod_cast qp.pos
  have two : (2:ℝ)≤q := by exact_mod_cast qp.two_le
  have den : (0:ℝ)<q-1 := by linarith
  have inv : (base q)⁻¹≤1+2/(q:ℝ) := by
    have e : (base q)⁻¹=1+1/((q:ℝ)-1) := by unfold base;field_simp [qpos.ne',den.ne'] <;> ring
    rw [e]; apply add_le_add_right
    apply (div_le_div_iff₀ den qpos).mpr; linarith
  apply (pow_le_pow_left₀ (inv_nonneg.mpr (base_pos qp).le) inv 3).trans
  let t := 2/(q:ℝ)
  have nn : 0≤t := by dsimp [t]; positivity
  have le : t≤1 := (div_le_one qpos).mpr two
  have sq : t^2≤t := by nlinarith only [mul_nonneg nn (sub_nonneg.mpr le)]
  have cu : t^3≤t^2 := by nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr le)]
  have eq : (14:ℝ)/q=7*t := by dsimp [t];ring
  change (1+t)^3≤_
  rw [eq]; nlinarith only [sq,cu]

private theorem weight_prod {C : ℝ} (S : Finset ℕ) (pr : ∀ q ∈ S, Nat.Prime q) :
    (∏ q ∈ S,C/(q:ℝ))=coeff C (∏ q ∈ S,q) := by
  rw [prod_div_distrib,prod_const,coeff,Nat.primeFactors_prod pr,Nat.cast_prod]

/-- Every squarefree divisor corresponds to a subset of the prime support. -/
theorem expand_weight (C : ℝ) (n : ℕ) : divisorWeight C n =
    ∑ S ∈ n.primeFactors.powerset, coeff C (∏ q ∈ S,q) := by
  rw [divisorWeight,prod_one_add]
  apply sum_congr rfl
  intro S hs
  exact weight_prod S fun q hq => Nat.prime_of_mem_primeFactors (mem_powerset.mp hs hq)

theorem penalty_nonneg (n : ℕ) : 0≤penalty n :=
  prod_nonneg fun q hq => pow_nonneg (inv_nonneg.mpr (base_pos (Nat.prime_of_mem_primeFactors hq)).le) _

end A337121Sieve
