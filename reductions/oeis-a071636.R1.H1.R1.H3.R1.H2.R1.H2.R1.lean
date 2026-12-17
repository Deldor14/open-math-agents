import OMAReductions.R_oeis_a071636_R1_H1_R1_H3_R1_H2_R1
import Mathlib

/-
Every n with 600 < n <= 738 and n % 24 = 18 is a sum of primes
congruent to 5 and 13 modulo 24. The leftover is every such n > 738.
-/

namespace OMA.R_oeis_a071636_R1_H1_R1_H3_R1_H2_R1_H2_R1

private theorem exists_618 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 618 :=
  ⟨5, 613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_642 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 642 :=
  ⟨29, 613, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_666 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 666 :=
  ⟨5, 661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_690 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 690 :=
  ⟨29, 661, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_714 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 714 :=
  ⟨5, 709, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_738 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = 738 :=
  ⟨5, 733, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 600 < n) (hN : n ≤ 738) (hm : n % 24 = 18) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n := by
  have hdis : n = 618 ∨ n = 642 ∨ n = 666 ∨ n = 690 ∨ n = 714 ∨ n = 738 := by omega
  rcases hdis with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_618
  · exact exists_642
  · exact exists_666
  · exact exists_690
  · exact exists_714
  · exact exists_738

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 738 → n % 24 = 18 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 738 < n → n % 24 = 18 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 13 ∧ p + q = n

theorem H1_holds : H1 := by
  intro n hn hN hm
  exact exists_of_range n hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H1_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hgt hm
  by_cases hle : n ≤ 738
  · exact h1 n hgt hle hm
  · exact h2 n (Nat.lt_of_not_ge hle) hm

end OMA.R_oeis_a071636_R1_H1_R1_H3_R1_H2_R1_H2_R1
