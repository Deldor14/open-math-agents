import OMAReductions.R_oeis_a000954_R1_H2_R1_H2_R1
import Mathlib

/-
Every even n with 1302 < n <= 1324 is a sum of two primes.
The leftover is every even n > 1324.
-/

namespace OMA.R_oeis_a000954_R1_H2_R1_H2_R1_H2_R1

private theorem exists_1303 (he : Even 1303) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1303 :=
  absurd he (by decide)
private theorem exists_1304 (he : Even 1304) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1304 :=
  ⟨3, 1301, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1305 (he : Even 1305) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1305 :=
  absurd he (by decide)
private theorem exists_1306 (he : Even 1306) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1306 :=
  ⟨3, 1303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1307 (he : Even 1307) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1307 :=
  absurd he (by decide)
private theorem exists_1308 (he : Even 1308) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1308 :=
  ⟨5, 1303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1309 (he : Even 1309) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1309 :=
  absurd he (by decide)
private theorem exists_1310 (he : Even 1310) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1310 :=
  ⟨3, 1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1311 (he : Even 1311) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1311 :=
  absurd he (by decide)
private theorem exists_1312 (he : Even 1312) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1312 :=
  ⟨5, 1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1313 (he : Even 1313) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1313 :=
  absurd he (by decide)
private theorem exists_1314 (he : Even 1314) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1314 :=
  ⟨7, 1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1315 (he : Even 1315) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1315 :=
  absurd he (by decide)
private theorem exists_1316 (he : Even 1316) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1316 :=
  ⟨13, 1303, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1317 (he : Even 1317) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1317 :=
  absurd he (by decide)
private theorem exists_1318 (he : Even 1318) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1318 :=
  ⟨11, 1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1319 (he : Even 1319) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1319 :=
  absurd he (by decide)
private theorem exists_1320 (he : Even 1320) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1320 :=
  ⟨13, 1307, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1321 (he : Even 1321) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1321 :=
  absurd he (by decide)
private theorem exists_1322 (he : Even 1322) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1322 :=
  ⟨3, 1319, by norm_num, by norm_num, by norm_num⟩
private theorem exists_1323 (he : Even 1323) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1323 :=
  absurd he (by decide)
private theorem exists_1324 (he : Even 1324) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = 1324 :=
  ⟨3, 1321, by norm_num, by norm_num, by norm_num⟩

private theorem exists_of_range (n : ℕ) (hn : 1302 < n) (h2 : 2 < n) (hN : n ≤ 1324) (he : Even n) :
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n := by
  have h0 : 1303 ≤ n := Nat.succ_le_of_lt hn
  interval_cases n
  · exact exists_1303 he
  · exact exists_1304 he
  · exact exists_1305 he
  · exact exists_1306 he
  · exact exists_1307 he
  · exact exists_1308 he
  · exact exists_1309 he
  · exact exists_1310 he
  · exact exists_1311 he
  · exact exists_1312 he
  · exact exists_1313 he
  · exact exists_1314 he
  · exact exists_1315 he
  · exact exists_1316 he
  · exact exists_1317 he
  · exact exists_1318 he
  · exact exists_1319 he
  · exact exists_1320 he
  · exact exists_1321 he
  · exact exists_1322 he
  · exact exists_1323 he
  · exact exists_1324 he

def H1 : Prop :=
  ∀ n : ℕ, 1302 < n → 2 < n → n ≤ 1324 → Even n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

def H2 : Prop :=
  ∀ n : ℕ, 1324 < n → 2 < n → Even n →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ p + q = n

theorem H1_holds : H1 := by
  intro n hn h2 hN he
  exact exists_of_range n hn h2 hN he

theorem main : H1 → H2 → OMA.R_oeis_a000954_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hgt h2lt he
  by_cases hle : n ≤ 1324
  · exact h1 n hgt h2lt hle he
  · exact h2 n (Nat.lt_of_not_ge hle) h2lt he

end OMA.R_oeis_a000954_R1_H2_R1_H2_R1_H2_R1
