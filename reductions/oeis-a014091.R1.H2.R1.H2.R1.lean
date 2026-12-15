import OMAReductions.R_oeis_a014091_R1_H2_R1
import Mathlib

/-
Every even n with 1152 < n <= 1172 is a sum of two primes.
Odd inputs in that range are impossible. The leftover is every even n > 1172.
-/

namespace OMA.R_oeis_a014091_R1_H2_R1_H2_R1

private theorem exists_1153 (he : 1153 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1153 = p + q :=
  absurd he (by norm_num)
private theorem exists_1154 (he : 1154 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1154 = p + q :=
  ⟨3, 1151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1155 (he : 1155 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1155 = p + q :=
  absurd he (by norm_num)
private theorem exists_1156 (he : 1156 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1156 = p + q :=
  ⟨3, 1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1157 (he : 1157 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1157 = p + q :=
  absurd he (by norm_num)
private theorem exists_1158 (he : 1158 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1158 = p + q :=
  ⟨5, 1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1159 (he : 1159 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1159 = p + q :=
  absurd he (by norm_num)
private theorem exists_1160 (he : 1160 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1160 = p + q :=
  ⟨7, 1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1161 (he : 1161 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1161 = p + q :=
  absurd he (by norm_num)
private theorem exists_1162 (he : 1162 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1162 = p + q :=
  ⟨11, 1151, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1163 (he : 1163 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1163 = p + q :=
  absurd he (by norm_num)
private theorem exists_1164 (he : 1164 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1164 = p + q :=
  ⟨11, 1153, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1165 (he : 1165 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1165 = p + q :=
  absurd he (by norm_num)
private theorem exists_1166 (he : 1166 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1166 = p + q :=
  ⟨3, 1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1167 (he : 1167 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1167 = p + q :=
  absurd he (by norm_num)
private theorem exists_1168 (he : 1168 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1168 = p + q :=
  ⟨5, 1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1169 (he : 1169 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1169 = p + q :=
  absurd he (by norm_num)
private theorem exists_1170 (he : 1170 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1170 = p + q :=
  ⟨7, 1163, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1171 (he : 1171 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1171 = p + q :=
  absurd he (by norm_num)
private theorem exists_1172 (he : 1172 % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ 1172 = p + q :=
  ⟨19, 1153, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 1152 < n) (hN : n ≤ 1172) (he : n % 2 = 0) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q := by
  have h0 : 1153 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_1153 he
  · exact exists_1154 he
  · exact exists_1155 he
  · exact exists_1156 he
  · exact exists_1157 he
  · exact exists_1158 he
  · exact exists_1159 he
  · exact exists_1160 he
  · exact exists_1161 he
  · exact exists_1162 he
  · exact exists_1163 he
  · exact exists_1164 he
  · exact exists_1165 he
  · exact exists_1166 he
  · exact exists_1167 he
  · exact exists_1168 he
  · exact exists_1169 he
  · exact exists_1170 he
  · exact exists_1171 he
  · exact exists_1172 he

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n % 2 = 0 → 1152 < n → n ≤ 1172 →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

def H2 : Prop :=
  ∀ n : ℕ, 2 < n → n % 2 = 0 → 1172 < n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ n = p + q

theorem H1_holds : H1 := by
  intro n _h2 he hn hN
  exact exists_of_range n hn hN he

theorem main : H1 → H2 → OMA.R_oeis_a014091_R1_H2_R1.H2 := by
  intro h1 h2 n h2n he hgt
  by_cases hle : n ≤ 1172
  · exact h1 n h2n he hgt hle
  · exact h2 n h2n he (Nat.lt_of_not_ge hle)

end OMA.R_oeis_a014091_R1_H2_R1_H2_R1
