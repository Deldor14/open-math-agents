import OMAReductions.R_oeis_a230261_R1
import Mathlib

/-
Every n with 73 < n <= 88 is p + q with q > 0 and p, p+6 and q^4+1 prime, and p + q = 2*n - 1.
The leftover is every n > 88.
-/

namespace OMA.R_oeis_a230261_R1_H2_R2

private theorem at_74 :
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * 74 - 1 :=
  ⟨131, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_75 :
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * 75 - 1 :=
  ⟨103, 46, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_76 :
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * 76 - 1 :=
  ⟨131, 20, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_77 :
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * 77 - 1 :=
  ⟨151, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_78 :
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * 78 - 1 :=
  ⟨151, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_79 :
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * 79 - 1 :=
  ⟨151, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_80 :
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * 80 - 1 :=
  ⟨157, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_81 :
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * 81 - 1 :=
  ⟨157, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_82 :
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * 82 - 1 :=
  ⟨157, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_83 :
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * 83 - 1 :=
  ⟨131, 34, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_84 :
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * 84 - 1 :=
  ⟨151, 16, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_85 :
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * 85 - 1 :=
  ⟨167, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_86 :
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * 86 - 1 :=
  ⟨167, 4, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_87 :
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * 87 - 1 :=
  ⟨167, 6, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem at_88 :
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * 88 - 1 :=
  ⟨173, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

private theorem band (n : ℕ) (h3 : 3 < n) (hgt : 73 < n) (hle : n ≤ 88) :
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * n - 1 := by
  have h0 : 74 ≤ n := Nat.succ_le_of_lt hgt
  interval_cases n
  · exact at_74
  · exact at_75
  · exact at_76
  · exact at_77
  · exact at_78
  · exact at_79
  · exact at_80
  · exact at_81
  · exact at_82
  · exact at_83
  · exact at_84
  · exact at_85
  · exact at_86
  · exact at_87
  · exact at_88

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → 73 < n → n ≤ 88 →
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * n - 1

def H2 : Prop :=
  ∀ n : ℕ, 3 < n → 88 < n →
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * n - 1

theorem H1_holds : H1 := by
  intro n h3 hgt hle
  exact band n h3 hgt hle

theorem main : H1 → H2 → OMA.R_oeis_a230261_R1.H2 := by
  intro h1 h2 n h3 hgt
  by_cases hle : n ≤ 88
  · exact h1 n h3 hgt hle
  · exact h2 n h3 (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a230261_R1_H2_R2
