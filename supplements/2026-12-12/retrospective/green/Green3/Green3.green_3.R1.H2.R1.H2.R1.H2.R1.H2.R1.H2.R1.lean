import OMAReductions.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Finite prefix counts under simultaneous outer hits. A telescope forces dense
windows at every scale through the least element. Reflecting the middle prefix
in the last point gives six consecutive possible distances around each reflected
upper point, whenever they lie below twice the least element.
Original Lean proof by @Deldor14. -/

namespace OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset

/-- At minimum five, any four points in nine consecutive cells include a full
run of four. A separation of eight between extreme points leaves only its endpoints. -/
private lemma four_run_of_nine (T : Finset ℕ) (h5 : 5 ∈ T)
    (hsep : ∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l)
    (t : ℕ) (hd : 3 < (T.filter (fun x => t ≤ x ∧ x < t+9)).card) :
    ∃ b : ℕ, Icc b (b+3) ⊆ T := by
  classical
  let W := T.filter (fun x => t ≤ x ∧ x < t+9)
  change 3 < W.card at hd
  have hW : W.Nonempty := card_pos.mp (by omega)
  let b := W.min' hW
  let c := W.max' hW
  have hb : b ∈ W := W.min'_mem hW
  have hc : c ∈ W := W.max'_mem hW
  obtain ⟨hbT,htb,_⟩ := mem_filter.mp hb
  obtain ⟨hcT,_,hct⟩ := mem_filter.mp hc
  have hbc := hsep b hbT 5 h5 c hcT
  by_cases hs : c ≤ b+3
  · have hsub : W ⊆ Icc b (b+3) := by
      intro x hx
      exact mem_Icc.mpr ⟨W.min'_le x hx,(W.le_max' x hx).trans hs⟩
    have hcard : (Icc b (b+3)).card ≤ W.card := by rw [Nat.card_Icc]; omega
    have he := eq_of_subset_of_card_le hsub hcard
    exact ⟨b,he ▸ (filter_subset _ T : W ⊆ T)⟩
  · have h8 : c = b+8 := by omega
    have hpair : W ⊆ {b,c} := by
      intro x hx
      have hxT := (mem_filter.mp hx).1
      have hbx := hsep b hbT 5 h5 x hxT
      have hcx := hsep x hxT 5 h5 c hcT
      have hlo : b ≤ x := W.min'_le x hx
      have hhi : x ≤ c := W.le_max' x hx
      simp only [mem_insert,mem_singleton]
      omega
    have hh := card_le_card hpair
    have hne : b ≠ c := by omega
    simp [hne] at hh
    omega

/-- A local occupancy bound at any scale through the minimum suffices. -/
def H1 : Prop := ∀ (T : Finset ℕ) (a u h : ℕ), (∀ x ∈ T, a ≤ x) → u ∈ T → u+2*a ∈ T →
    0 < h → h ≤ a → (∀ z : ℕ, (T.filter (fun x => z ≤ x ∧ x < z+3*h)).card ≤ h) →
    (T.filter (· < u)).card + (T.filter (· < u+a)).card + (T.filter (· < u+2*a)).card < u+a

/-- A reflection supplies a quantitative lower bound for the number of local differences. -/
def H2 : Prop := ∀ (T : Finset ℕ) (a u k d : ℕ), (∀ x ∈ T, a ≤ x) → u ∈ T → d < 2*a →
    u+2*a ≤ k+1 → k < u+3*a →
    (∀ x ∈ T, ∀ y ∈ T, x+y ≠ k) → (∀ x ∈ T, ∀ y ∈ T, x+y+d ≠ k) →
    (T.filter (· < u)).card + 1 + (T.filter (· < u+a)).card + (T.filter (· < u+2*a)).card ≤
      u+a + ((T.filter (· ≤ u)).filter (fun x => x+d ∈ T)).card

/-- The remaining sets possess a dense window at every scale, and every reflected
point in the last two windows forces nearby differences in the first window. -/
def H3 : Prop := ∀ (T : Finset ℕ) (a u : ℕ), a ∈ T → u ∈ T → u+2*a ∈ T →
    (∀ i ∈ T, a ≤ i ∧ i ≤ u+2*a) →
    (∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, l+1 < i+j ∨ i+j+2 < l) →
    5 ≤ a → u+a+1 < 3*T.card → (∀ x ∈ T, x+4 < 2*a ∨ 2*a+2 < x) →
    (∀ d e : ℕ, e ≤ a → d+e < 2*a →
      (∀ x ∈ T, x ≤ u → x+d ∉ T) → (∀ x ∈ T, x < u+a → x+e ∉ T) →
        ∃ x ∈ T, x ≤ u ∧ x+(d+e) ∈ T) →
    2*a < u → (T.filter (· < (2*a))).card+3 ≤ (T.filter (· < u)).card →
    (∀ v : ℕ, a ≤ v → (T.filter (· < u)).card ≤ (T.filter (· < (v+1))).card+1 → ¬ (∀ d : ℕ, a < d → d ≤ v+2 → ∃ z ∈ T, z ≤ d+1 ∧ d ≤ z+2)) →
    (∀ h : ℕ, 0 < h → h ≤ a → ∃ t : ℕ, a ≤ t ∧ t+3*h ≤ u+2*a+1 ∧
      h < (T.filter (fun x => t ≤ x ∧ x < t+3*h)).card) →
    (a=5 → ∃ b : ℕ, Icc b (b+3) ⊆ T) →
    (∀ z ∈ T, ∀ d : ℕ, d < 2*a → u+2*a ≤ z+d+2 → z+d ≤ u+2*a+3 →
      ∃ x ∈ T, x ≤ u ∧ x+d ∈ T) →
    (T.filter (· < u)).card + (T.filter (· < u+a)).card +
      (T.filter (· < u+2*a)).card < u+a

theorem main : H1 → H2 → H3 → OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro blocks reflect tail T a u ha hu hu2 bounds sep ha5 dense gap offsets wide many gaps
  have hmin (x : ℕ) (hx : x ∈ T) := (bounds x hx).1
  by_contra! hfail
  have crowded (h : ℕ) (hh : 0 < h) (hle : h ≤ a) :
      ∃ t : ℕ, a ≤ t ∧ t+3*h ≤ u+2*a+1 ∧
        h < (T.filter (fun x => t ≤ x ∧ x < t+3*h)).card := by
    by_contra! hno
    have hw (z : ℕ) : (T.filter (fun x => z ≤ x ∧ x < z+3*h)).card ≤ h := by
      let b := max a (min z (u+2*a+1-3*h))
      have ab : a ≤ b := le_max_left _ _
      have be : b+3*h ≤ u+2*a+1 := by dsimp [b]; omega
      have hsub : T.filter (fun x => z ≤ x ∧ x < z+3*h) ⊆
          T.filter (fun x => b ≤ x ∧ x < b+3*h) := by
        intro x hx
        obtain ⟨hx,hl,hr⟩ := mem_filter.mp hx
        obtain ⟨xa,xe⟩ := bounds x hx
        apply mem_filter.mpr
        refine ⟨hx,?_⟩
        dsimp [b]
        omega
      exact (card_le_card hsub).trans (hno b ab be)
    exact (not_lt_of_ge hfail) (blocks T a u h hmin hu hu2 hh hle hw)
  have hruns (h : a=5) : ∃ b : ℕ, Icc b (b+3) ⊆ T := by
    obtain ⟨t,_,_,hfour⟩ := crowded 3 (by decide) (by omega)
    exact four_run_of_nine T (h ▸ ha) sep t hfour
  have forced (z : ℕ) (hz : z ∈ T) (d : ℕ) (hd : d < 2*a)
      (hl : u+2*a ≤ z+d+2) (hr : z+d ≤ u+2*a+3) :
      ∃ x ∈ T, x ≤ u ∧ x+d ∈ T := by
    let s := u+2*a
    let k := min (s+1) (max (s-1) (z+d))
    have hk₁ : u+2*a ≤ k+1 := by dsimp [k,s]; omega
    have hk₂ : k < u+3*a := by dsimp [k,s]; omega
    have hn₁ (x : ℕ) (hx : x ∈ T) (y : ℕ) (hy : y ∈ T) : x+y ≠ k := by
      intro he
      have hs := sep x hx y hy (u+2*a) hu2
      dsimp [k,s] at he
      omega
    have hn₂ (x : ℕ) (hx : x ∈ T) (y : ℕ) (hy : y ∈ T) : x+y+d ≠ k := by
      intro he
      have hs := sep x hx y hy z hz
      dsimp [k,s] at he
      omega
    have hc := reflect T a u k d hmin hu hd hk₁ hk₂ hn₁ hn₂
    have hpos : 0 < ((T.filter (· ≤ u)).filter (fun x => x+d ∈ T)).card := by omega
    obtain ⟨x,hx⟩ := card_pos.mp hpos
    obtain ⟨hx,hxd⟩ := mem_filter.mp hx
    obtain ⟨hx,hxu⟩ := mem_filter.mp hx
    exact ⟨x,hx,hxu,hxd⟩
  exact (not_lt_of_ge hfail) (tail T a u ha hu hu2 bounds sep ha5 dense gap offsets wide many gaps crowded hruns forced)

end OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
