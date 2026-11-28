import Mathlib

/-! A weighted thinning estimate for triples on a finite set. The kernel
is symmetric in the two endpoints. The load controlling a root need
only be available when it is an endpoint of the triple. -/

namespace Erdos142EndpointThinning
open Finset

private def total {ι : Type*} (S : Finset ι) (f : ι → ι → ι → ℝ) : ℝ :=
  ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, f i j k

private theorem reverse_total {ι : Type*} (S : Finset ι) (f : ι → ι → ι → ℝ) :
    total S (fun i j k => f k j i) = total S f := by
  unfold total
  calc
    _ = ∑ i ∈ S, ∑ k ∈ S, ∑ j ∈ S, f k j i := by
      exact sum_congr rfl fun i _ => sum_comm
    _ = ∑ k ∈ S, ∑ i ∈ S, ∑ j ∈ S, f k j i := sum_comm
    _ = _ := sum_congr rfl fun k _ => sum_comm

/-- For independent thinning with probabilities c*w(i)*exp(-H(i)),
the left side, multiplied by c³, is the expected weight on triples
with three distinct sites if the kernel vanishes on coincidences.
No information on the loads rooted at a midpoint is required. -/
theorem endpoint_thinning {ι : Type*} (S : Finset ι) (w H : ι → ℝ)
    (K : ι → ι → ι → ℝ) (C : ℝ) (wpos : ∀ i ∈ S, 0 ≤ w i)
    (hpos : ∀ i ∈ S, 0 ≤ H i)
    (kpos : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, 0 ≤ K i j k)
    (symm : ∀ i j k, K i j k = K k j i)
    (load : ∀ i ∈ S, ∑ j ∈ S, ∑ k ∈ S, w j * w k * K i j k ≤ C * (1 + H i)) :
    (∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S,
      (w i * Real.exp (-H i)) * (w j * Real.exp (-H j)) *
        (w k * Real.exp (-H k)) * K i j k) ≤
      C * ∑ i ∈ S, w i * Real.exp (-H i) := by
  let r := fun i => Real.exp (-H i)
  let f := fun i j k => (w i * r i ^ 2) * (w j * w k * K i j k)
  let g := fun i j k => (w i * r i) * (w j * r j) * (w k * r k) * K i j k
  have rpos (i) : 0 ≤ r i := (Real.exp_pos _).le
  have rone (j) (hj : j ∈ S) : r j ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hpos j hj))
  have term (i j k) (hi : i ∈ S) (hj : j ∈ S) (hk : k ∈ S) :
      2 * g i j k ≤ f i j k + f k j i := by
    have hh := mul_le_mul_of_nonneg_left (rone j hj) (mul_nonneg (rpos i) (rpos k))
    have prod : 2 * (r i * r j * r k) ≤ r i ^ 2 + r k ^ 2 := by
      nlinarith only [hh, sq_nonneg (r i - r k)]
    have wt : 0 ≤ w i * w j * w k * K i j k :=
      mul_nonneg (mul_nonneg (mul_nonneg (wpos i hi) (wpos j hj)) (wpos k hk)) (kpos i hi j hj k hk)
    calc
      2 * g i j k = (w i * w j * w k * K i j k) * (2 * (r i * r j * r k)) := by
        dsimp only [g]; ring
      _ ≤ (w i * w j * w k * K i j k) * (r i ^ 2 + r k ^ 2) :=
        mul_le_mul_of_nonneg_left prod wt
      _ = f i j k + f k j i := by
        dsimp only [f]
        calc
          _ = w i * r i ^ 2 * (w j * w k * K i j k) +
                w k * r k ^ 2 * (w j * w i * K i j k) := by ring
          _ = _ := by nth_rw 2 [symm i j k]
  have compare : 2 * total S g ≤ total S f + total S (fun i j k => f k j i) := by
    unfold total
    simp only [mul_sum, ←sum_add_distrib]
    exact sum_le_sum fun i hi => sum_le_sum fun j hj => sum_le_sum fun k hk => term i j k hi hj hk
  rw [reverse_total S f] at compare
  have single (i) (hi : i ∈ S) :
      ∑ j ∈ S, ∑ k ∈ S, f i j k ≤ C * (w i * r i) := by
    have cc : 0 ≤ C := by
      have loadpos : 0 ≤ ∑ j ∈ S, ∑ k ∈ S, w j * w k * K i j k :=
        sum_nonneg fun j hj => sum_nonneg fun k hk =>
          mul_nonneg (mul_nonneg (wpos j hj) (wpos k hk)) (kpos i hi j hj k hk)
      exact nonneg_of_mul_nonneg_left (loadpos.trans (load i hi)) (by linarith [hpos i hi])
    have decay : r i * (1 + H i) ≤ 1 := by
      dsimp only [r]
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
      linarith only [Real.add_one_le_exp (H i)]
    calc
      _ = w i * r i ^ 2 * (∑ j ∈ S, ∑ k ∈ S, w j * w k * K i j k) := by
        simp only [f,mul_sum]
      _ ≤ w i * r i ^ 2 * (C * (1 + H i)) :=
        mul_le_mul_of_nonneg_left (load i hi) (mul_nonneg (wpos i hi) (sq_nonneg _))
      _ = (C * (w i * r i)) * (r i * (1 + H i)) := by ring
      _ ≤ _ := mul_le_of_le_one_right (mul_nonneg cc (mul_nonneg (wpos i hi) (rpos i))) decay
  change total S g ≤ C * ∑ i ∈ S, w i * r i
  calc
    _ ≤ total S f := by linarith only [compare]
    _ ≤ ∑ i ∈ S, C * (w i * r i) := sum_le_sum single
    _ = _ := (mul_sum ..).symm

#print axioms endpoint_thinning
end Erdos142EndpointThinning
