import OMAReductions.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! The two least remaining minima. Missing differences split the sets into short groups.
The first dense group, translated against later full groups, supplies empty positions
to compensate for their excess cardinality. Original Lean proofs by @Deldor14. -/

namespace OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Finset

/-- The family with least element five. -/
def H1 : Prop := ∀ (T : Finset ℕ) (u : ℕ), 5 ∈ T → u ∈ T → u+10 ∈ T →
    (∀ x ∈ T, 5 ≤ x ∧ x ≤ u+10) →
    (∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) →
    (∀ x ∈ T, x+4 < 10 ∨ 12 < x) → (∃ b : ℕ, Icc b (b+3) ⊆ T) →
    (T.filter (· < u)).card + (T.filter (· < u+5)).card + (T.filter (· < u+10)).card < u+5

/-- The family with least element six. -/
def H2 : Prop := ∀ (T : Finset ℕ) (u : ℕ), 6 ∈ T → u ∈ T → u+12 ∈ T →
    (∀ x ∈ T, 6 ≤ x ∧ x ≤ u+12) →
    (∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) →
    (∀ x ∈ T, x+4 < 12 ∨ 14 < x) →
    (∃ z : ℕ, 3 < (T.filter (fun x => z ≤ x ∧ x < z+9)).card) →
    (T.filter (· < u)).card + (T.filter (· < u+6)).card + (T.filter (· < u+12)).card < u+6

/-- Remaining configurations have least element at least seven. -/
def H3 : Prop := ∀ (T : Finset ℕ) (a u : ℕ), a ∈ T → u ∈ T → u+2*a ∈ T →
    (∀ i ∈ T, a ≤ i ∧ i ≤ u+2*a) →
    (∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) →
    7 ≤ a → u+a+1 < 3*T.card → (∀ x ∈ T, x+4 < 2*a ∨ 2*a+2 < x) →
    (∀ d e : ℕ, e ≤ a → d+e < 2*a →
      (∀ x ∈ T, x ≤ u → x+d ∉ T) → (∀ x ∈ T, x < u+a → x+e ∉ T) →
        ∃ x ∈ T, x ≤ u ∧ x+(d+e) ∈ T) →
    2*a < u → (T.filter (· < (2*a))).card+3 ≤ (T.filter (· < u)).card →
    (∀ v : ℕ, a ≤ v → (T.filter (· < u)).card ≤ (T.filter (· < (v+1))).card+1 → ¬ (∀ d : ℕ, a < d → d ≤ v+2 → ∃ z ∈ T, z ≤ d+1 ∧ d ≤ z+2)) →
    (∀ h : ℕ, 0 < h → h ≤ a → ∃ t : ℕ, a ≤ t ∧ t+3*h ≤ u+2*a+1 ∧
      h < (T.filter (fun x => t ≤ x ∧ x < t+3*h)).card) →
    (∀ z ∈ T, ∀ d : ℕ, d < 2*a → u+2*a ≤ z+d+2 → z+d ≤ u+2*a+3 →
      ∃ x ∈ T, x ≤ u ∧ x+d ∈ T) →
    (T.filter (· < u)).card + (T.filter (· < u+a)).card +
      (T.filter (· < u+2*a)).card < u+a

theorem main : H1 → H2 → H3 → OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro five six tail T a u ha hu hu2 bounds sep h5 dense gap offsets wide many gaps crowded runs forced
  by_cases h : a=5
  · subst a
    exact five T u ha hu hu2 bounds sep gap (runs rfl)
  by_cases q : a=6
  · subst a
    obtain ⟨z,_,_,hz⟩ := crowded 3 (by decide) (by decide)
    exact six T u ha hu hu2 bounds sep gap ⟨z,hz⟩
  exact tail T a u ha hu hu2 bounds sep (by omega) dense gap offsets wide many gaps crowded forced

end OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
