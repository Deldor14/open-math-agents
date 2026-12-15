import OMAReductions.R_oeis_a338139_R1_H2_R1
import Mathlib

/-
Every n with 450 < n <= 470 is a sum of four squares with z <= w and with
x^2 + 26*y^2 - 11*x*y a power of two. The leftover is the same claim for every n > 470.
-/

namespace OMA.R_oeis_a338139_R1_H2_R1_H2_R1

private theorem exists_451 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 451 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 3, 21, 0, by decide, by decide, by decide⟩
private theorem exists_452 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 452 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 3, 21, 4, by decide, by decide, by decide⟩
private theorem exists_453 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 453 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 14, 16, 0, by decide, by decide, by decide⟩
private theorem exists_454 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 454 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 14, 16, 4, by decide, by decide, by decide⟩
private theorem exists_455 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 455 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 1, 3, 21, 3, by decide, by decide, by decide⟩
private theorem exists_456 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 456 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 14, 16, 2, by decide, by decide, by decide⟩
private theorem exists_457 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 457 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 1, 14, 16, 3, by decide, by decide, by decide⟩
private theorem exists_458 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 458 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 4, 21, 0, by decide, by decide, by decide⟩
private theorem exists_459 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 459 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 13, 17, 0, by decide, by decide, by decide⟩
private theorem exists_460 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 460 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 13, 17, 4, by decide, by decide, by decide⟩
private theorem exists_461 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 461 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨2, 0, 4, 21, 2, by decide, by decide, by decide⟩
private theorem exists_462 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 462 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 10, 19, 0, by decide, by decide, by decide⟩
private theorem exists_463 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 463 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 10, 19, 4, by decide, by decide, by decide⟩
private theorem exists_464 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 464 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨6, 2, 10, 18, 3, by decide, by decide, by decide⟩
private theorem exists_465 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 465 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 8, 20, 0, by decide, by decide, by decide⟩
private theorem exists_466 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 466 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 8, 20, 4, by decide, by decide, by decide⟩
private theorem exists_467 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 467 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 5, 21, 0, by decide, by decide, by decide⟩
private theorem exists_468 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 468 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 5, 21, 4, by decide, by decide, by decide⟩
private theorem exists_469 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 469 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 0, 12, 18, 0, by decide, by decide, by decide⟩
private theorem exists_470 :
    ∃ x y z w k : ℕ, z ≤ w ∧ 470 = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  refine ⟨1, 1, 12, 18, 4, by decide, by decide, by decide⟩

private theorem exists_of_range (n : ℕ) (hn : 450 < n) (hN : n ≤ 470) (_hpos : 0 < n) :
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k := by
  have h0 : 451 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_451
  · exact exists_452
  · exact exists_453
  · exact exists_454
  · exact exists_455
  · exact exists_456
  · exact exists_457
  · exact exists_458
  · exact exists_459
  · exact exists_460
  · exact exists_461
  · exact exists_462
  · exact exists_463
  · exact exists_464
  · exact exists_465
  · exact exists_466
  · exact exists_467
  · exact exists_468
  · exact exists_469
  · exact exists_470

def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 470 → 0 < n →
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k

def H2 : Prop :=
  ∀ n : ℕ, 470 < n → 0 < n →
    ∃ x y z w k : ℕ, z ≤ w ∧ n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧
      (x ^ 2 + 26 * y ^ 2 - 11 * x * y : ℤ) = 2 ^ k

theorem H1_holds : H1 := by
  intro n hn hN hpos
  exact exists_of_range n hn hN hpos

theorem main : H1 → H2 → OMA.R_oeis_a338139_R1_H2_R1.H2 := by
  intro h1 h2 n hgt hpos
  by_cases hle : n ≤ 470
  · exact h1 n hgt hle hpos
  · exact h2 n (Nat.lt_of_not_ge hle) hpos

end OMA.R_oeis_a338139_R1_H2_R1_H2_R1
