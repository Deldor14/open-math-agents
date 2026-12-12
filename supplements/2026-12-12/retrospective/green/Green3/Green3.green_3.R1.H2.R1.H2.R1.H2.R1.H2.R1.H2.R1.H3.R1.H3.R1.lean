import OMAReductions.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

/-! A surviving configuration admits a short discrepancy-maximizing interval
strictly between twice the minimum and the middle threshold. Its two endpoints
and two doubled prefix bounds are available. Based on Franchi, Gowers and
Yip, arXiv:2607.06073, section 4. Lean proof by @Deldor14. -/

namespace OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1

open Finset

/-- Excluding early and late maximum-discrepancy intervals. -/
def H1 : Prop := ∀ (T : Finset ℕ) (a u : ℕ), a ∈ T → u ∈ T → u+2*a ∈ T →
    2*a < u → 1 < a → (∀ x ∈ T, a ≤ x) →
    (∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) →
    ((T.filter (· < u)).card + (T.filter (· < u+a)).card +
      (T.filter (· < u+2*a)).card < u+a) ∨ ∃ L w : ℕ, 2*a < L ∧ L+w < u+a ∧ 0 < w ∧ w < a ∧
      L ∈ T ∧ L+w-1 ∈ T ∧ (∀ s n : ℕ, s+n ≤ u+2*a →
        2*(T.filter (fun x => s ≤ x ∧ x < s+n)).card+w ≤
        2*(T.filter (fun x => L ≤ x ∧ x < L+w)).card+n) ∧
      (∀ z : ℕ, z ≤ u+2*a → L+z ∈ T →
        2*(T.filter (· < z)).card + (T.filter (· < L+z)).card ≤ z+(T.filter (· < L)).card) ∧
      3*(T.filter (· < L+w-a)).card ≤ L+w-2*a

/-- The remaining short interior maximum and its prefix bounds. -/
def H2 : Prop := ∀ (T : Finset ℕ) (a u : ℕ), a ∈ T → u ∈ T → u+2*a ∈ T →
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
    ∀ L w : ℕ, 2*a < L → L+w < u+a → 0 < w → w < a → L ∈ T → L+w-1 ∈ T →
    (∀ s n : ℕ, s+n ≤ u+2*a →
        2*(T.filter (fun x => s ≤ x ∧ x < s+n)).card+w ≤
        2*(T.filter (fun x => L ≤ x ∧ x < L+w)).card+n) →
    (∀ z : ℕ, z ≤ u+2*a → L+z ∈ T →
        2*(T.filter (· < z)).card + (T.filter (· < L+z)).card ≤ z+(T.filter (· < L)).card) →
    3*(T.filter (· < L+w-a)).card ≤ L+w-2*a →
    (T.filter (· < u)).card + (T.filter (· < u+a)).card +
      (T.filter (· < u+2*a)).card < u+a

theorem main : H1 → H2 → OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro maximum tail T a u ha hu hu2 bounds sep ha7 dense gap offsets wide many gaps crowded forced
  rcases maximum T a u ha hu hu2 wide (by omega) (fun x hx => (bounds x hx).1) sep with solved | info
  · exact solved
  obtain ⟨L,w,hl,hr,hw,hwa,hL,hR,hmax,hd,hf⟩ := info
  exact tail T a u ha hu hu2 bounds sep ha7 dense gap offsets wide many gaps crowded forced
    L w hl hr hw hwa hL hR hmax hd hf

end OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1
