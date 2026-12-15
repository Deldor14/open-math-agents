import OMAReductions.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-
Every n with 6300 < n <= 6320 is a sum of three primes.
The leftover is every n > 6320.
-/

namespace OMA.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1_H2_R1

private theorem exists_6301 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6301 :=
  ⟨3, 11, 6287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6302 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6302 :=
  ⟨2, 13, 6287, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6303 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6303 :=
  ⟨2, 2, 6299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6304 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6304 :=
  ⟨2, 3, 6299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6305 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6305 :=
  ⟨2, 2, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6306 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6306 :=
  ⟨2, 3, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6307 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6307 :=
  ⟨3, 3, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6308 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6308 :=
  ⟨2, 5, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6309 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6309 :=
  ⟨3, 5, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6310 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6310 :=
  ⟨2, 7, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6311 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6311 :=
  ⟨3, 7, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6312 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6312 :=
  ⟨2, 11, 6299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6313 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6313 :=
  ⟨3, 11, 6299, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6314 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6314 :=
  ⟨2, 11, 6301, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6315 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6315 :=
  ⟨2, 2, 6311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6316 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6316 :=
  ⟨2, 3, 6311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6317 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6317 :=
  ⟨3, 3, 6311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6318 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6318 :=
  ⟨2, 5, 6311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6319 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6319 :=
  ⟨3, 5, 6311, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_6320 :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = 6320 :=
  ⟨2, 7, 6311, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 6300 < n) (hN : n ≤ 6320) :
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n := by
  have h0 : 6301 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_6301
  · exact exists_6302
  · exact exists_6303
  · exact exists_6304
  · exact exists_6305
  · exact exists_6306
  · exact exists_6307
  · exact exists_6308
  · exact exists_6309
  · exact exists_6310
  · exact exists_6311
  · exact exists_6312
  · exact exists_6313
  · exact exists_6314
  · exact exists_6315
  · exact exists_6316
  · exact exists_6317
  · exact exists_6318
  · exact exists_6319
  · exact exists_6320

def H1 : Prop :=
  ∀ n : ℕ, 6300 < n → n ≤ 6320 → 5 < n →
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

def H2 : Prop :=
  ∀ n : ℕ, 6320 < n → 5 < n →
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

theorem H1_holds : H1 := by
  intro n hn hN _h5
  exact exists_of_range n hn hN

theorem main : H1 → H2 → OMA.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hgt h5
  by_cases hle : n ≤ 6320
  · exact h1 n hgt hle h5
  · exact h2 n (Nat.lt_of_not_ge hle) h5

end OMA.R_oeis_a059998_R1_H2_R1_H2_R1_H2_R1_H2_R1
