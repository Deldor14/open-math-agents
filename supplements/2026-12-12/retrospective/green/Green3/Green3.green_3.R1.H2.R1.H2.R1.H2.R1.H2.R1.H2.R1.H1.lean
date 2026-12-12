import OMAReductions.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Three equally spaced prefix counts. Original Lean proof by @Deldor14. -/

open Finset

private lemma prefix_growth (T : Finset ℕ) (m p : ℕ) :
    (T.filter (· < m+p)).card = (T.filter (· < m)).card +
      (T.filter (fun x => m ≤ x ∧ x < m+p)).card := by
  let P := T.filter (· < m)
  let Q := T.filter (fun x => m ≤ x ∧ x < m+p)
  have hun : T.filter (· < m+p) = P ∪ Q := by
    ext x
    by_cases hx : x ∈ T
    · simp only [P,Q,mem_filter,mem_union,hx,true_and]
      omega
    · simp [P,Q,hx]
  have hdis : Disjoint P Q := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨_,hl⟩ := mem_filter.mp hx
    obtain ⟨_,hr,_⟩ := mem_filter.mp hy
    omega
  rw [hun,card_union_of_disjoint hdis]

private lemma first_count (T : Finset ℕ) (a n : ℕ) (hmin : ∀ x ∈ T, a ≤ x) :
    (T.filter (· < a+n)).card ≤ n := by
  have hs : T.filter (· < a+n) ⊆ Ico a (a+n) := by
    intro x hx
    obtain ⟨hx,hxn⟩ := mem_filter.mp hx
    exact mem_Ico.mpr ⟨hmin x hx,hxn⟩
  simpa using card_le_card hs

private lemma mono_count (T : Finset ℕ) {m n : ℕ} (h : m ≤ n) :
    (T.filter (· < m)).card ≤ (T.filter (· < n)).card :=
  card_le_card (fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans_le h⟩)

/-- The three shifted counts telescope when their threshold moves by h. -/
private lemma three_spaced (T : Finset ℕ) (a h t : ℕ) (hh : 0 < h)
    (hmin : ∀ x ∈ T, a ≤ x)
    (hwin : ∀ z : ℕ, (T.filter (fun x => z ≤ x ∧ x < z+3*h)).card ≤ h) :
    (T.filter (· < a+t)).card + (T.filter (· < a+t+h)).card +
      (T.filter (· < a+t+2*h)).card ≤ t+2*h := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases ht : h ≤ t
    · let r := t-h
      have er : r+h=t := Nat.sub_add_cancel ht
      have hr : r<t := by omega
      have hprev := ih r hr
      have rise := prefix_growth T (a+r) (3*h)
      have hsmall := hwin (a+r)
      rw [show a+r+3*h = a+t+2*h by omega] at rise hsmall
      rw [show a+r+h=a+t by omega,show a+r+2*h=a+t+h by omega] at hprev
      omega
    · have hs : T.filter (· < a+t+2*h) ⊆ T.filter (fun x => a ≤ x ∧ x < a+3*h) := by
        intro x hx
        obtain ⟨hx,hxn⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨hx,hmin x hx,by omega⟩
      have h1 := first_count T a t hmin
      have h3 := (card_le_card hs).trans (hwin a)
      have h2 := (mono_count T (show a+t+h ≤ a+t+2*h by omega)).trans h3
      omega

private lemma gain_at_hit (T : Finset ℕ) {t : ℕ} (ht : t ∈ T) :
    (T.filter (· < t)).card < (T.filter (· < t+1)).card :=
  card_lt_card <| Finset.ssubset_iff_subset_ne.mpr ⟨
    fun _ hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,(mem_filter.mp hx).2.trans (Nat.lt_succ_self _)⟩,
    fun he => by
      have h : t ∈ T.filter (· < t+1) := mem_filter.mpr ⟨ht,by omega⟩
      rw [←he] at h
      exact (lt_irrefl t) (mem_filter.mp h).2⟩

/-- At a double outer hit, every scale h through the minimum must have
a window of length 3h with at least h+1 points, or the required strict bound holds. -/
private lemma residual_of_uniform_blocks (T : Finset ℕ) (a u h : ℕ)
    (hmin : ∀ x ∈ T, a ≤ x) (hu : u ∈ T) (hu2 : u+2*a ∈ T)
    (hh : 0 < h) (hsmall : h ≤ a)
    (hwin : ∀ z : ℕ, (T.filter (fun x => z ≤ x ∧ x < z+3*h)).card ≤ h) :
    (T.filter (· < u)).card + (T.filter (· < u+a)).card + (T.filter (· < u+2*a)).card < u+a := by
  have hau := hmin u hu
  let t := u+a+1-2*h
  have he : t+2*h = u+a+1 := Nat.sub_add_cancel (by omega)
  have bound := three_spaced T a h t hh hmin hwin
  have ha₁ := mono_count T (show u+1 ≤ a+t by omega)
  have ha₂ := mono_count T (show u+a ≤ a+t+h by omega)
  rw [show a+t+2*h=u+2*a+1 by omega] at bound
  have h₁ := gain_at_hit T hu
  have h₃ := gain_at_hit T hu2
  omega

theorem OMA.solution : OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  exact residual_of_uniform_blocks
