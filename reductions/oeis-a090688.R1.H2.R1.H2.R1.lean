import OMAReductions.R_oeis_a090688_R1_H2_R1
import Mathlib

/-
Every non-square k with 550 < k <= 570 has x >= 1 with k*x^2 - 1 prime.
The leftover is every such k > 570.
-/

namespace OMA.R_oeis_a090688_R1_H2_R1_H2_R1

private theorem exists_551 (hs : ¬ (2 < 551 ∧ IsSquare 551)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (551 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_552 (hs : ¬ (2 < 552 ∧ IsSquare 552)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (552 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_553 (hs : ¬ (2 < 553 ∧ IsSquare 553)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (553 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_554 (hs : ¬ (2 < 554 ∧ IsSquare 554)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (554 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_555 (hs : ¬ (2 < 555 ∧ IsSquare 555)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (555 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_556 (hs : ¬ (2 < 556 ∧ IsSquare 556)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (556 * x ^ 2 - 1) :=
  ⟨3, by norm_num, by norm_num⟩
private theorem exists_557 (hs : ¬ (2 < 557 ∧ IsSquare 557)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (557 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_558 (hs : ¬ (2 < 558 ∧ IsSquare 558)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (558 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_559 (hs : ¬ (2 < 559 ∧ IsSquare 559)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (559 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_560 (hs : ¬ (2 < 560 ∧ IsSquare 560)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (560 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_561 (hs : ¬ (2 < 561 ∧ IsSquare 561)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (561 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_562 (hs : ¬ (2 < 562 ∧ IsSquare 562)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (562 * x ^ 2 - 1) :=
  ⟨6, by norm_num, by norm_num⟩
private theorem exists_563 (hs : ¬ (2 < 563 ∧ IsSquare 563)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (563 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_564 (hs : ¬ (2 < 564 ∧ IsSquare 564)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (564 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩
private theorem exists_565 (hs : ¬ (2 < 565 ∧ IsSquare 565)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (565 * x ^ 2 - 1) :=
  ⟨12, by norm_num, by norm_num⟩
private theorem exists_566 (hs : ¬ (2 < 566 ∧ IsSquare 566)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (566 * x ^ 2 - 1) :=
  ⟨5, by norm_num, by norm_num⟩
private theorem exists_567 (hs : ¬ (2 < 567 ∧ IsSquare 567)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (567 * x ^ 2 - 1) :=
  ⟨2, by norm_num, by norm_num⟩
private theorem exists_568 (hs : ¬ (2 < 568 ∧ IsSquare 568)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (568 * x ^ 2 - 1) :=
  ⟨18, by norm_num, by norm_num⟩
private theorem exists_569 (hs : ¬ (2 < 569 ∧ IsSquare 569)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (569 * x ^ 2 - 1) :=
  ⟨4, by norm_num, by norm_num⟩
private theorem exists_570 (hs : ¬ (2 < 570 ∧ IsSquare 570)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (570 * x ^ 2 - 1) :=
  ⟨1, by norm_num, by norm_num⟩

private theorem exists_of_range (k : ℕ) (hn : 550 < k) (hN : k ≤ 570)
    (hs : ¬ (2 < k ∧ IsSquare k)) :
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1) := by
  have h0 : 551 ≤ k := Nat.succ_le_of_lt hn
  interval_cases k
  · exact exists_551 hs
  · exact exists_552 hs
  · exact exists_553 hs
  · exact exists_554 hs
  · exact exists_555 hs
  · exact exists_556 hs
  · exact exists_557 hs
  · exact exists_558 hs
  · exact exists_559 hs
  · exact exists_560 hs
  · exact exists_561 hs
  · exact exists_562 hs
  · exact exists_563 hs
  · exact exists_564 hs
  · exact exists_565 hs
  · exact exists_566 hs
  · exact exists_567 hs
  · exact exists_568 hs
  · exact exists_569 hs
  · exact exists_570 hs

def H1 : Prop :=
  ∀ k : ℕ, 550 < k → k ≤ 570 → 1 ≤ k → ¬ (2 < k ∧ IsSquare k) →
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1)

def H2 : Prop :=
  ∀ k : ℕ, 570 < k → 1 ≤ k → ¬ (2 < k ∧ IsSquare k) →
    ∃ x : ℕ, 1 ≤ x ∧ Nat.Prime (k * x ^ 2 - 1)

theorem H1_holds : H1 := by
  intro k hn hN _h1 hs
  exact exists_of_range k hn hN hs

theorem main : H1 → H2 → OMA.R_oeis_a090688_R1_H2_R1.H2 := by
  intro h1 h2 k hgt h1k hs
  by_cases hle : k ≤ 570
  · exact h1 k hgt hle h1k hs
  · exact h2 k (Nat.lt_of_not_ge hle) h1k hs

end OMA.R_oeis_a090688_R1_H2_R1_H2_R1
