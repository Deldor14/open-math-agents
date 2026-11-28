import BinaryFibonacciCarries
import Mathlib.Data.ZMod.Basic

/-! Reduction modulo F_(j+1) preserves nonzero legal carry defects for
j binary digits. The zero-carry equivalence includes the trivial group
when j=1. -/

namespace Erdos142BinaryFibonacci
open Finset

private def weighted (j : ℕ) (c : ℕ → ℤ) : ℤ :=
  ∑ i ∈ range j, c i * (Nat.fib i : ℤ)

private theorem weighted_ne_zero (j : ℕ) (c : ℕ → ℤ) (start : c 0=0)
    (bound : ∀ i<j, -1≤c i ∧ c i≤1) (adjacent : ∀ i, i+1<j → 0≤c i*c (i+1))
    (witness : ∃ i<j, c i ≠ 0) : weighted j c ≠ 0 := by
  induction j with
  | zero => obtain ⟨i,h,_⟩ := witness; omega
  | succ j ih =>
    by_cases h : c j=0
    · change (∑ i ∈ range (j+1), c i*(Nat.fib i : ℤ)) ≠ 0
      rw [sum_range_succ,h,zero_mul,add_zero]
      apply ih (fun i hi => bound i (by omega)) (fun i hi => adjacent i (by omega))
      obtain ⟨i,small,nonzero⟩ := witness
      have diff : i≠j := fun e => nonzero (by simpa [e] using h)
      exact ⟨i,by omega,nonzero⟩
    · cases j with
      | zero => exact (h start).elim
      | succ n =>
        exact last_dominates n c (fun i hi => bound i (by omega)) (adjacent n (by omega)) h

private theorem size_bound (j : ℕ) (c : ℕ → ℤ) (bound : ∀ i<j, -1≤c i ∧ c i≤1) :
    |weighted j c| < (Nat.fib (j+1) : ℤ) := by
  have b (i) (hi : i∈range j) : |c i| ≤ 1 := abs_le.mpr (bound i (mem_range.mp hi))
  calc
    |weighted j c| ≤ ∑ i ∈ range j, |c i*(Nat.fib i : ℤ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range j, (Nat.fib i : ℤ) := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
      simpa using mul_le_mul_of_nonneg_right (b i hi) (Int.natCast_nonneg (Nat.fib i))
    _ < (Nat.fib (j+1) : ℤ) := by
      rw [Nat.fib_succ_eq_succ_sum]
      push_cast
      omega

/-- Zero in the cyclic group occurs exactly for the all-zero carry
word. The first carry is fixed at zero as in binary addition. -/
theorem residue_zero_iff (j : ℕ) (c : ℕ → ℤ) (start : c 0=0)
    (bound : ∀ i<j, -1≤c i ∧ c i≤1) (adjacent : ∀ i, i+1<j → 0≤c i*c (i+1)) :
    ((∑ i ∈ range j, c i*(Nat.fib i : ℤ) : ℤ) : ZMod (Nat.fib (j+1))) = 0 ↔
      ∀ i<j, c i=0 := by
  change (weighted j c : ZMod (Nat.fib (j+1))) = 0 ↔ _
  constructor
  · intro zero i hi
    by_contra nz
    have nonzero := weighted_ne_zero j c start bound adjacent ⟨i,hi,nz⟩
    have small := abs_lt.mp (size_bound j c bound)
    obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp zero
    have fibpos : 0 < (Nat.fib (j+1) : ℤ) := by
      exact_mod_cast Nat.fib_pos.mpr (show 0 < j+1 by omega)
    rcases lt_trichotomy k 0 with neg|eq|pos
    · have p := mul_le_mul_of_nonneg_left (show k≤ -1 by omega) fibpos.le
      nlinarith
    · simp [eq] at hk
      exact nonzero hk
    · have p := mul_le_mul_of_nonneg_left (show 1≤k by omega) fibpos.le
      nlinarith
  · intro h
    have z : weighted j c=0 := sum_eq_zero fun i hi => by rw [h i (mem_range.mp hi),zero_mul]
    simp [z]

theorem one_bit_group : Nat.card (ZMod (Nat.fib (1+1))) = 1 := by
  rw [show Nat.fib (1+1) = 1 by decide, Nat.card_eq_fintype_card, ZMod.card]

#print axioms residue_zero_iff
#print axioms one_bit_group
end Erdos142BinaryFibonacci
