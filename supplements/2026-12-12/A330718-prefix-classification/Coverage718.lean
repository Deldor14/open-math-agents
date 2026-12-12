import Weak718
import OMAReductions.R_oeis_a330718_R1

namespace Mixed718
open OMA.S_oeis_a330718

/-- Combine the new odd-prime lists with the even obstruction from the merged parent. -/
theorem weak_on_progressions {n : ℕ} (hn : 3<n) (h : ¬ Nat.Coprime 6042 n) :
    ((n:ℤ) ∣ a n) ↔ n=19 ∨ n=53 := by
  by_cases even : 2∣n
  · have no : ¬ ((n:ℤ) ∣ a n) := fun v =>
      OMA.R_oeis_a330718_R1.numerator_not_even hn ((show (2:ℤ) ∣ (n:ℤ) by exact_mod_cast even).trans v)
    constructor
    · intro v;exact (no v).elim
    · rintro (rfl|rfl) <;> norm_num at even
  apply weak_test hn
  by_contra! hdiv
  apply h
  change Nat.Coprime (2*3*19*53) n
  simp only [Nat.coprime_mul_iff_left]
  exact ⟨⟨⟨Nat.prime_two.coprime_iff_not_dvd.mpr even,Nat.prime_three.coprime_iff_not_dvd.mpr hdiv.1⟩,
    (by decide : Nat.Prime 19).coprime_iff_not_dvd.mpr hdiv.2.1⟩,
    (by decide : Nat.Prime 53).coprime_iff_not_dvd.mpr hdiv.2.2⟩

theorem root_on_progressions {n : ℕ} (hn : 3<n) (h : ¬ Nat.Coprime 6042 n)
    (test : (n:ℤ)^2 ∣ a n) : n.Prime := by
  have v := (weak_on_progressions hn h).mp ((dvd_pow_self _ (by decide : (2:ℕ)≠0)).trans test)
  rcases v with rfl|rfl <;> decide

/-- Number of covered residue classes in one full period. -/
theorem covered_card : ((Finset.range 6042).filter (fun j => ¬ Nat.Coprime 6042 j)).card=4170 := by
  decide +kernel

end Mixed718
