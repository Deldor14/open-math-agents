import OMAReductions.R_oeis_a306513_R1_H2_R1
import Mathlib

/-
Every n with 450 < n <= 470 is half the sum of the totients of two coprime
arguments. The leftover is every n > 470.
-/

namespace OMA.R_oeis_a306513_R1_H2_R1_H2_R1

private theorem exists_451 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 451 := by
  refine ⟨17, 887, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_452 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 452 := by
  refine ⟨19, 887, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_453 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 453 := by
  refine ⟨31, 877, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_454 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 454 := by
  refine ⟨3, 907, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_455 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 455 := by
  refine ⟨5, 907, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_456 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 456 := by
  refine ⟨3, 911, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_457 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 457 := by
  refine ⟨5, 911, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_458 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 458 := by
  refine ⟨7, 911, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_459 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 459 := by
  refine ⟨13, 907, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_460 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 460 := by
  refine ⟨3, 919, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_461 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 461 := by
  refine ⟨5, 919, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_462 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 462 := by
  refine ⟨7, 919, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_463 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 463 := by
  refine ⟨17, 911, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_464 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 464 := by
  refine ⟨11, 919, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_465 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 465 := by
  refine ⟨3, 929, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_466 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 466 := by
  refine ⟨5, 929, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_467 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 467 := by
  refine ⟨7, 929, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_468 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 468 := by
  refine ⟨19, 919, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_469 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 469 := by
  refine ⟨3, 937, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide
private theorem exists_470 :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * 470 := by
  refine ⟨5, 937, by decide, by decide,
    (Nat.coprime_primes (by norm_num) (by norm_num)).mpr (by decide), ?_⟩
  rw [Nat.totient_prime (by norm_num), Nat.totient_prime (by norm_num)]
  try decide

private theorem exists_of_range (n : ℕ) (hn : 450 < n) (hN : n ≤ 470) :
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n := by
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
  ∀ n : ℕ, 450 < n → n ≤ 470 →
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 470 < n →
    ∃ q r : ℕ, 0 < q ∧ 0 < r ∧ Nat.Coprime q r ∧ Nat.totient q + Nat.totient r = 2 * n

theorem H1_holds : H1 := by
  intro n hn hN
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a306513_R1_H2_R1.H2 := by
  intro h1 h2 n hgt
  by_cases hle : n ≤ 470
  · exact h1 n hgt hle
  · exact h2 n (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a306513_R1_H2_R1_H2_R1
