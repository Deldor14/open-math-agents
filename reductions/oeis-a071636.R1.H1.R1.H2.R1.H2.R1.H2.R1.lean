import OMAReductions.R_oeis_a071636_R1_H1_R1_H2_R1_H2_R1
import Mathlib

/-
Every n with 600 < n <= 730 and n % 24 = 10 is a sum of two primes
both congruent to 5 modulo 24. The leftover is every such n > 730.
-/

namespace OMA.R_oeis_a071636_R1_H1_R1_H2_R1_H2_R1_H2_R1

private theorem exists_610 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 5 ∧ p + q = 610 :=
  ⟨53, 557, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_634 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 5 ∧ p + q = 634 :=
  ⟨173, 461, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_658 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 5 ∧ p + q = 658 :=
  ⟨5, 653, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_682 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 5 ∧ p + q = 682 :=
  ⟨5, 677, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_706 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 5 ∧ p + q = 706 :=
  ⟨5, 701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
private theorem exists_730 :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 5 ∧ p + q = 730 :=
  ⟨29, 701, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 600 < n) (hN : n ≤ 730) (hm : n % 24 = 10) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 5 ∧ p + q = n := by
  have hdis : n = 610 ∨ n = 634 ∨ n = 658 ∨ n = 682 ∨ n = 706 ∨ n = 730 := by omega
  rcases hdis with rfl | rfl | rfl | rfl | rfl | rfl
  · exact exists_610
  · exact exists_634
  · exact exists_658
  · exact exists_682
  · exact exists_706
  · exact exists_730

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 730 → n % 24 = 10 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 5 ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 730 < n → n % 24 = 10 →
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p % 24 = 5 ∧ q % 24 = 5 ∧ p + q = n

theorem H1_holds : H1 := by
  intro n hn hN hm
  exact exists_of_range n hn hN hm

theorem main : H1 → H2 → OMA.R_oeis_a071636_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hgt hm
  by_cases hle : n ≤ 730
  · exact h1 n hgt hle hm
  · exact h2 n (Nat.lt_of_not_ge hle) hm

end OMA.R_oeis_a071636_R1_H1_R1_H2_R1_H2_R1_H2_R1
