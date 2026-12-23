import OMAReductions.R_oeis_a154285_R1
import Mathlib

/-
Every n with 300 < n <= 312 is an odd prime plus two Lucas numbers, at least one of them odd.
The leftover is every n > 312.
-/

namespace OMA.R_oeis_a154285_R1_H2_R2

open OMA.S_oeis_a154285

private theorem at_301 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧
      p + lucas s + lucas t = 301 :=
  ⟨293, 1, 4, by norm_num, by norm_num, Or.inl (by decide), by decide⟩

private theorem at_302 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧
      p + lucas s + lucas t = 302 :=
  ⟨293, 0, 4, by norm_num, by norm_num, Or.inr (by decide), by decide⟩

private theorem at_303 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧
      p + lucas s + lucas t = 303 :=
  ⟨179, 1, 10, by norm_num, by norm_num, Or.inl (by decide), by decide⟩

private theorem at_304 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧
      p + lucas s + lucas t = 304 :=
  ⟨179, 0, 10, by norm_num, by norm_num, Or.inr (by decide), by decide⟩

private theorem at_305 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧
      p + lucas s + lucas t = 305 :=
  ⟨293, 1, 5, by norm_num, by norm_num, Or.inl (by decide), by decide⟩

private theorem at_306 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧
      p + lucas s + lucas t = 306 :=
  ⟨293, 0, 5, by norm_num, by norm_num, Or.inr (by decide), by decide⟩

private theorem at_307 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧
      p + lucas s + lucas t = 307 :=
  ⟨277, 1, 7, by norm_num, by norm_num, Or.inl (by decide), by decide⟩

private theorem at_308 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧
      p + lucas s + lucas t = 308 :=
  ⟨277, 0, 7, by norm_num, by norm_num, Or.inr (by decide), by decide⟩

private theorem at_309 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧
      p + lucas s + lucas t = 309 :=
  ⟨307, 1, 1, by norm_num, by norm_num, Or.inl (by decide), by decide⟩

private theorem at_310 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧
      p + lucas s + lucas t = 310 :=
  ⟨307, 0, 1, by norm_num, by norm_num, Or.inr (by decide), by decide⟩

private theorem at_311 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧
      p + lucas s + lucas t = 311 :=
  ⟨307, 1, 2, by norm_num, by norm_num, Or.inl (by decide), by decide⟩

private theorem at_312 :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧
      p + lucas s + lucas t = 312 :=
  ⟨307, 0, 2, by norm_num, by norm_num, Or.inr (by decide), by decide⟩

private theorem band (n : ℕ) (hgt : 300 < n) (hle : n ≤ 312) (h5 : 5 ≤ n) :
    ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧
      p + lucas s + lucas t = n := by
  have h0 : 301 ≤ n := Nat.succ_le_of_lt hgt
  interval_cases n
  · exact at_301
  · exact at_302
  · exact at_303
  · exact at_304
  · exact at_305
  · exact at_306
  · exact at_307
  · exact at_308
  · exact at_309
  · exact at_310
  · exact at_311
  · exact at_312

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 312 →
    (5 ≤ n → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧
      p + lucas s + lucas t = n)

def H2 : Prop :=
  ∀ n : ℕ, 312 < n →
    (5 ≤ n → ∃ p s t : ℕ, p.Prime ∧ Odd p ∧ (Odd (lucas s) ∨ Odd (lucas t)) ∧
      p + lucas s + lucas t = n)

theorem H1_holds : H1 := by
  intro n hgt hle h5
  exact band n hgt hle h5

theorem main : H1 → H2 → OMA.R_oeis_a154285_R1.H2 := by
  intro h1 h2 n hgt h5
  by_cases hle : n ≤ 312
  · exact h1 n hgt hle h5
  · exact h2 n (Nat.lt_of_not_ge hle) h5

end OMA.R_oeis_a154285_R1_H2_R2
