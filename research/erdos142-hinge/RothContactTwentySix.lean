import RothPaddedContacts
import RothNineteenUpper

open Finset Erdos142ContactCount Erdos142JointContacts

namespace Erdos142ContactTwentySix

noncomputable section
local instance : DecidablePred Contact := fun _ => Classical.propDecidable _

private theorem lower_ranks : 10 ≤ rothNumberNat 24 ∧ 11 ≤ rothNumberNat 26 := by
  let A : Finset ℕ := {0,1,4,6,10,15,17,18,22,23}
  let B : Finset ℕ := {0,1,4,6,10,15,17,18,22,23,25}
  have f : ThreeAPFree (↑A : Set ℕ) := threeAPFree_iff_eq_right.mpr (by decide)
  have g : ThreeAPFree (↑B : Set ℕ) := threeAPFree_iff_eq_right.mpr (by decide)
  exact ⟨f.le_rothNumberNat A (by decide) (by decide),g.le_rothNumberNat B (by decide) (by decide)⟩

private theorem short_caps : rothNumberNat 3 ≤ 2 ∧ rothNumberNat 4 ≤ 3 := by
  have o := rothNumberNat_le 1
  have t := Erdos142Scale.odd_interval 1 (by decide)
  change rothNumberNat 3 ≤ 2*rothNumberNat 1 at t
  have f := rothNumberNat_add_le 3 1
  change rothNumberNat 4 ≤ rothNumberNat 3+rothNumberNat 1 at f
  omega

private theorem record_cap {i : ℕ} (hi : 19 ≤ i) (h : Contact i) :
    19*rothNumberNat i ≤ i*8 := by
  simpa [Erdos142FutureRecords.at_nineteen] using actual_record h 19 (by decide) hi

private theorem conflict_24 {i : ℕ} (hi : 21 ≤ i) (hi' : i ≤ 23)
    (h : Contact i) (e : Contact 24) : False := by
  have a := record_cap (by omega) h
  have b := actual_record e i (by omega) (by omega)
  have d := lower_ranks.1
  interval_cases i <;> omega

private theorem conflict_21_23 (a : Contact 21) (b : Contact 23) : False := by
  have c := record_cap (by decide) a
  have d := actual_record b 21 (by decide) (by decide)
  have l := lower_ranks.2
  have u := short_caps.1
  have v := rothNumberNat_add_le 23 3
  change rothNumberNat 26 ≤ rothNumberNat 23+rothNumberNat 3 at v
  omega

/-- Every one-site test may pass on these four candidates with the given
anchor data, but the genuine interval has at most two contacts among them. -/
theorem at_most_two : ((Icc 21 24).filter Contact).card ≤ 2 := by
  by_cases z : Contact 24
  · have sub : (Icc 21 24).filter Contact ⊆ {24} := by
      intro i hi
      obtain ⟨p,h⟩ := mem_filter.mp hi
      obtain ⟨lo,up⟩ := mem_Icc.mp p
      by_cases last : i=24
      · simp [last]
      · exact (conflict_24 lo (by omega) h z).elim
    exact (card_le_card sub).trans (by decide)
  · by_cases first : Contact 21
    · have sub : (Icc 21 24).filter Contact ⊆ {21,22} := by
        intro i hi
        obtain ⟨p,h⟩ := mem_filter.mp hi
        obtain ⟨lo,up⟩ := mem_Icc.mp p
        interval_cases i
        · decide
        · decide
        · exact (conflict_21_23 first h).elim
        · exact (z h).elim
      exact (card_le_card sub).trans (by decide)
    · have sub : (Icc 21 24).filter Contact ⊆ {22,23} := by
        intro i hi
        obtain ⟨p,h⟩ := mem_filter.mp hi
        obtain ⟨lo,up⟩ := mem_Icc.mp p
        interval_cases i
        · exact (first h).elim
        · decide
        · decide
        · exact (z h).elim
      exact (card_le_card sub).trans (by decide)

/-- A count of two in the same window and an explicit lower witness then
determine the endpoint rank without the identities of the two contacts. -/
theorem equality_of_two (count : 2 ≤ ((Icc 21 24).filter Contact).card) :
    rothNumberNat 26 = 11 := by
  have low := lower_ranks.2
  by_contra! neq
  have high : 12 ≤ rothNumberNat 26 := by omega
  have c2 := rothNumberNat_le 2
  obtain ⟨c3,c4⟩ := short_caps
  have c26 := rothNumberNat_add_le 22 4
  have d26 := rothNumberNat_add_le 23 3
  have e26 := rothNumberNat_add_le 24 2
  change rothNumberNat 26 ≤ rothNumberNat 22+rothNumberNat 4 at c26
  change rothNumberNat 26 ≤ rothNumberNat 23+rothNumberNat 3 at d26
  change rothNumberNat 26 ≤ rothNumberNat 24+rothNumberNat 2 at e26
  have impossible (i j : ℕ) (lo : 21 ≤ i) (lt : i < j) (hi : j ≤ 24)
      (x : Contact i) (y : Contact j) : False := by
    have a := record_cap (by omega) x
    have b := record_cap (by omega) y
    have c := actual_record y i (by omega) lt.le
    have il : i ≤ 23 := by omega
    interval_cases i <;> interval_cases j <;> omega
  obtain ⟨i,hi,j,hj,diff⟩ := one_lt_card.mp count
  obtain ⟨pi,x⟩ := mem_filter.mp hi
  obtain ⟨pj,y⟩ := mem_filter.mp hj
  obtain ⟨il,iu⟩ := mem_Icc.mp pi
  obtain ⟨jl,ju⟩ := mem_Icc.mp pj
  rcases lt_or_gt_of_ne diff with h|h
  · exact impossible i j il h ju x y
  · exact impossible j i jl h iu y x

end
end Erdos142ContactTwentySix
#print axioms Erdos142ContactTwentySix.at_most_two
#print axioms Erdos142ContactTwentySix.equality_of_two
