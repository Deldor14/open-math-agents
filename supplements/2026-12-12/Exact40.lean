import Pratt40
import Multiplicity
namespace SafeMaxima
open Finset SafeWindows PrimeCheck
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000

theorem exact25 : (∀ n, (hits n 25).card ≤ 9) ∧ (hits 117704 25).card = 9 := by
  refine ⟨first25.1, le_antisymm (first25.1 _) ?_⟩
  let J : Finset ℕ := {0, 2, 4, 8, 10, 14, 16, 20, 22}
  have c : J.card=9 := by decide +kernel
  have sub : J ⊆ hits 117704 25 := by
    intro i hi
    simp only [J,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      refine mem_filter.mpr ⟨mem_range.mpr (by decide),?_⟩ <;>
      rw [sum_eq_offset _ (by decide)]
    · rw [show 117704 + offsets[0+1]! = 117709 by decide +kernel]
      exact p117709
    · rw [show 117704 + offsets[2+1]! = 117727 by decide +kernel]
      exact p117727
    · rw [show 117704 + offsets[4+1]! = 117797 by decide +kernel]
      exact p117797
    · rw [show 117704 + offsets[8+1]! = 118213 by decide +kernel]
      exact p118213
    · rw [show 117704 + offsets[10+1]! = 118619 by decide +kernel]
      exact p118619
    · rw [show 117704 + offsets[14+1]! = 119971 by decide +kernel]
      exact p119971
    · rw [show 117704 + offsets[16+1]! = 120917 by decide +kernel]
      exact p120917
    · rw [show 117704 + offsets[20+1]! = 123289 by decide +kernel]
      exact p123289
    · rw [show 117704 + offsets[22+1]! = 124991 by decide +kernel]
      exact p124991
  exact c ▸ card_le_card sub

theorem exact40 : (∀ n, (hits n 40).card ≤ 14) ∧ (hits 5036403865045 40).card = 14 := by
  refine ⟨first40.1, le_antisymm (first40.1 _) ?_⟩
  let J : Finset ℕ := {1, 3, 7, 9, 13, 15, 19, 21, 25, 27, 31, 33, 37, 39}
  have c : J.card=14 := by decide +kernel
  have sub : J ⊆ hits 5036403865045 40 := by
    intro i hi
    simp only [J,mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      refine mem_filter.mpr ⟨mem_range.mpr (by decide),?_⟩ <;>
      rw [sum_eq_offset _ (by decide)]
    · rw [show 5036403865045 + offsets[1+1]! = 5036403865057 by decide +kernel]
      exact p5036403865057
    · rw [show 5036403865045 + offsets[3+1]! = 5036403865091 by decide +kernel]
      exact p5036403865091
    · rw [show 5036403865045 + offsets[7+1]! = 5036403865387 by decide +kernel]
      exact p5036403865387
    · rw [show 5036403865045 + offsets[9+1]! = 5036403865733 by decide +kernel]
      exact p5036403865733
    · rw [show 5036403865045 + offsets[13+1]! = 5036403866929 by decide +kernel]
      exact p5036403866929
    · rw [show 5036403865045 + offsets[15+1]! = 5036403867779 by decide +kernel]
      exact p5036403867779
    · rw [show 5036403865045 + offsets[19+1]! = 5036403869911 by decide +kernel]
      exact p5036403869911
    · rw [show 5036403865045 + offsets[21+1]! = 5036403871469 by decide +kernel]
      exact p5036403871469
    · rw [show 5036403865045 + offsets[25+1]! = 5036403875221 by decide +kernel]
      exact p5036403875221
    · rw [show 5036403865045 + offsets[27+1]! = 5036403877691 by decide +kernel]
      exact p5036403877691
    · rw [show 5036403865045 + offsets[31+1]! = 5036403883123 by decide +kernel]
      exact p5036403883123
    · rw [show 5036403865045 + offsets[33+1]! = 5036403886133 by decide +kernel]
      exact p5036403886133
    · rw [show 5036403865045 + offsets[37+1]! = 5036403893509 by decide +kernel]
      exact p5036403893509
    · rw [show 5036403865045 + offsets[39+1]! = 5036403897611 by decide +kernel]
      exact p5036403897611
  exact c ▸ card_le_card sub

end SafeMaxima
#print axioms SafeMaxima.exact40
#print axioms SafeMaxima.exact25
