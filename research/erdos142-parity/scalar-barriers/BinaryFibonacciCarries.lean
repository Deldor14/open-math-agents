import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic

/-! Signed carries for three binary words and dominance of their last
nonzero Fibonacci-weighted digit. -/

namespace Erdos142BinaryFibonacci
open Finset

/-- An allowed transition of two signed carries gives precisely a
permissible binary-column defect. -/
theorem carry_transition {x y : ℤ} (hx : -1≤x ∧ x≤1) (hy : -1≤y ∧ y≤1) :
    (-2≤2*y-x ∧ 2*y-x≤2) ↔ 0≤x*y := by
  obtain ⟨_,_⟩ := hx
  obtain ⟨_,_⟩ := hy
  interval_cases x <;> interval_cases y <;> decide

/-- Every allowed column defect is realized by three binary digits. -/
theorem exists_bit_column {e : ℤ} (lo : -2≤e) (hi : e≤2) :
    ∃ x y z : Fin 2, (x.val : ℤ)+z.val-2*y.val=e := by
  interval_cases e
  · exact ⟨0,1,0,by decide⟩
  · exact ⟨0,1,1,by decide⟩
  · exact ⟨0,0,0,by decide⟩
  · exact ⟨1,0,0,by decide⟩
  · exact ⟨1,0,1,by decide⟩

/-- A common weak order on each neighboring pair of bits prevents
opposite signs in the two coordinatewise differences. The chosen weak
order may alternate with the position. -/
theorem ordered_bits : ∀ x x' y y' : Fin 2,
    ((x≤x' ∧ y≤y') ∨ (x'≤x ∧ y'≤y)) →
      0 ≤ ((x.val : ℤ)-y.val)*((x'.val : ℤ)-y'.val) := by decide +kernel

/-- Summation by parts. At binary place values the internal
coefficients all vanish; at correction weights they are 2aᵢ−aᵢ₊₁. -/
theorem carry_sum (a c : ℕ → ℤ) (n : ℕ) :
    (∑ i ∈ range (n+1), a i*(2*c (i+1)-c i)) =
      -a 0*c 0 + (∑ i ∈ range n, c (i+1)*(2*a i-a (i+1))) +
        2*a n*c (n+1) := by
  induction n with
  | zero => simp; ring
  | succ n ih =>
    rw [sum_range_succ,ih,sum_range_succ]
    ring

/-- For aᵢ=Fᵢ₊₃ the internal coefficients of carry_sum are Fᵢ₊₁. -/
theorem correction_weight (i : ℕ) :
    2*(Nat.fib (i+3) : ℤ) - Nat.fib (i+4) = Nat.fib (i+1) := by
  have h : Nat.fib (i+4) = Nat.fib (i+2) + Nat.fib (i+3) := Nat.fib_add_two
  have h' : Nat.fib (i+3) = Nat.fib (i+1) + Nat.fib (i+2) := Nat.fib_add_two
  omega

private theorem sum_fibonacci (n : ℕ) :
    (∑ i ∈ range n, (Nat.fib i : ℤ)) + 1 = Nat.fib (n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    change _ = (Nat.fib (n+2) : ℤ)
    have h := Nat.fib_add_two (n:=n)
    omega

private theorem positive_last (n : ℕ) (c : ℕ → ℤ)
    (lower : ∀ i<n, -1≤c i) (previous : 0≤c n) (top : c (n+1)=1) :
    0 < ∑ i ∈ range (n+2), c i*(Nat.fib i : ℤ) := by
  have lower_sum : -(∑ i ∈ range n, (Nat.fib i : ℤ)) ≤
      ∑ i ∈ range n, c i*(Nat.fib i : ℤ) := by
    rw [←sum_neg_distrib]
    apply sum_le_sum
    intro i hi
    simpa using mul_le_mul_of_nonneg_right (lower i (mem_range.mp hi))
      (Int.natCast_nonneg (Nat.fib i))
  have prev := mul_nonneg previous (Int.natCast_nonneg (Nat.fib n))
  rw [sum_range_succ,sum_range_succ,top,one_mul]
  linarith only [lower_sum,prev,sum_fibonacci n]

/-- If the last digit of positive Fibonacci index is nonzero and its
predecessor has no opposite sign, then the signed sum is nonzero.
Earlier digits need only be in the three-element signed alphabet. -/
theorem last_dominates (n : ℕ) (c : ℕ → ℤ)
    (bound : ∀ i≤n+1, -1≤c i ∧ c i≤1)
    (adjacent : 0≤c n*c (n+1)) (last : c (n+1)≠0) :
    (∑ i ∈ range (n+2), c i*(Nat.fib i : ℤ)) ≠ 0 := by
  have h := bound (n+1) (by omega)
  rcases (show c (n+1)=1 ∨ c (n+1)= -1 by omega) with pos | neg
  · have prev : 0≤c n := by simpa [pos] using adjacent
    exact ne_of_gt (positive_last n c (fun i hi => (bound i (by omega)).1) prev pos)
  · have prev : 0 ≤ -c n := by simpa [neg] using adjacent
    have negated := positive_last n (fun i => -c i)
      (fun i hi => by have h' := (bound i (by omega)).2; omega) prev (by simp [neg])
    simp only [neg_mul,sum_neg_distrib] at negated
    omega

#print axioms carry_transition
#print axioms exists_bit_column
#print axioms ordered_bits
#print axioms carry_sum
#print axioms correction_weight
#print axioms last_dominates
end Erdos142BinaryFibonacci
