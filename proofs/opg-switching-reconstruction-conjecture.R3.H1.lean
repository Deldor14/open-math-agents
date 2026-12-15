import OMAReductions.R_opg_switching_reconstruction_conjecture_R3
import Mathlib

-- Step opg-switching-reconstruction-conjecture.R3.H1
-- Adapted from @AndrewG179, R1 (#119958), including the sign argument of @ax-co-3.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/13608a0254bbf8b6da92269bea8b02eb36506722/reductions/opg-switching-reconstruction-conjecture.R1.lean
-- R. Stanley, Reconstruction from vertex-switching, JCTB 38 (1985).
-- Here we keep a separating Walsh character, count its odd vertices explicitly,
-- and bound how many ordered pairs must occur in its support.

namespace OMA.SwitchWalsh
open OMA.S_opg_switching_reconstruction_conjecture
open scoped Classical

private theorem sw_adj {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (i x y : V) : (switch G i).Adj x y ↔ x ≠ y ∧ (if x=i ∨ y=i then ¬ G.Adj x y else G.Adj x y) := by
  have h := G.adj_comm x y
  change (_ ∧ (_ ∨ _)) ↔ _
  by_cases hx : x=i <;> by_cases hy : y=i <;> simp_all

private theorem orthogonal {α : Type} [Fintype α] (x y : α → ℤ)
    (hx : ∀ e, x e = 1 ∨ x e = -1) (hy : ∀ e, y e = 1 ∨ y e = -1) :
    (∑ M : Finset α, ∏ e ∈ M, x e * y e) = if x = y then 2^(Fintype.card α) else 0 := by
  classical
  rw [← Finset.powerset_univ, ← Finset.prod_add_one]
  split
  · rename_i h
    subst y
    have hs (e : α) : x e * x e + 1 = 2 := by rcases hx e with a|a <;> rw [a] <;> norm_num
    simp [hs]
  · rename_i h
    obtain ⟨e,he⟩ : ∃ e, x e ≠ y e := Function.ne_iff.mp h
    apply Finset.prod_eq_zero (Finset.mem_univ e)
    rcases hx e with a|a <;> rcases hy e with b|b <;> simp_all

private theorem balanced {V : Type} [Fintype V] (p : V → ℤ)
    (hp : ∀ i, p i = 1 ∨ p i = -1) (hm : (∏ i, p i) = 1) (hz : (∑ i, p i) = 0) :
    Fintype.card V % 4 = 0 ∧
    Fintype.card V = 2 * (Finset.univ.filter fun i => p i = -1).card := by
  let D := Finset.univ.filter fun i => p i = -1
  have prod : (-1 : ℤ)^D.card = 1 := by
    refine Eq.trans ?_ hm
    rw [← Finset.prod_const]
    unfold D
    rw [Finset.prod_filter]
    exact Finset.prod_congr rfl fun i _ => by rcases hp i with h|h <;> simp [h]
  have sum : (Fintype.card V : ℤ) - 2 * D.card = 0 := by
    have hs : (∑ _i ∈ D, (2:ℤ)) = ∑ i : V, (1 - p i) := by
      unfold D
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun i _ => by rcases hp i with h|h <;> norm_num [h]
    simp [Finset.sum_sub_distrib, hz] at hs
    omega
  obtain ⟨t, ht⟩ := (neg_one_pow_eq_one_iff_even (show (-1 : ℤ) ≠ 1 by decide)).mp prod
  change _ ∧ Fintype.card V = 2 * D.card
  omega

variable {V : Type} [Fintype V] [DecidableEq V]

noncomputable def moment (M : Finset (V × V)) (G : SimpleGraph V) : ℤ :=
  ∑ τ : V ≃ V, ∏ e ∈ M, if G.Adj (τ e.1) (τ e.2) then (-1:ℤ) else 1

def hit (i : V) (e : V × V) : Prop := (e.1=i ∧ e.2≠i) ∨ (e.2=i ∧ e.1≠i)

noncomputable def incidenceSign (M : Finset (V × V)) (i : V) : ℤ :=
  (-1)^((M.filter (hit i)).card)

/-- A pair of nonisomorphic graphs with equal switching decks differs on a moment.
Its incidence sign is negative on exactly half the vertices. -/
theorem obstruction (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj]
    (σ : V ≃ V) (hs : ∀ i, Nonempty (switch G i ≃g switch H (σ i))) (hne : ¬Nonempty (G ≃g H)) :
    Fintype.card V % 4 = 0 ∧ ∃ M : Finset (V × V), moment M G ≠ moment M H ∧
      Fintype.card V = 2 * (Finset.univ.filter fun i => incidenceSign M i = -1).card ∧
      Fintype.card V ≤ 4 * M.card := by
  classical
  let coord (A : SimpleGraph V) (τ : V ≃ V) (e : V × V) : ℤ :=
    if A.Adj (τ e.1) (τ e.2) then -1 else 1
  let coeff (M : Finset (V × V)) (A : SimpleGraph V) (τ : V ≃ V) :=
    ∏ e ∈ M, coord A τ e
  let orbit (M : Finset (V × V)) (A : SimpleGraph V) := ∑ τ, coeff M A τ
  have eigen_sign (M : Finset (V × V)) (i : V) : incidenceSign M i = 1 ∨ incidenceSign M i = -1 := by
    unfold incidenceSign
    exact neg_one_pow_eq_or ..

  have eigen_prod (M : Finset (V × V)) : ∏ i, incidenceSign M i = 1 := by
    classical
    have expand (i : V) : incidenceSign M i = ∏ e ∈ M, ((if e.1 = i then (-1:ℤ) else 1) * (if e.2 = i then -1 else 1)) := by
      unfold incidenceSign
      rw [← Finset.prod_const]
      rw [Finset.prod_filter]
      apply Finset.prod_congr rfl
      intro e _
      by_cases h₁ : e.1=i <;> by_cases h₂ : e.2=i <;> simp [hit,h₁,h₂]
    simp_rw [expand]
    rw [Finset.prod_comm]
    apply Finset.prod_eq_one
    intro e _
    rw [Finset.prod_mul_distrib]
    simp

  have orbit_iso (M : Finset (V × V)) {A B : SimpleGraph V} (f : A ≃g B) : orbit M A = orbit M B := by
    classical
    unfold orbit
    let T := (Equiv.refl V).equivCongr f.toEquiv
    rw [← T.sum_comp (fun τ => coeff M B τ)]
    apply Finset.sum_congr rfl
    intro τ _
    apply Finset.prod_congr rfl
    intro e _
    change (if A.Adj _ _ then _ else _) = (if B.Adj (f (τ e.1)) (f (τ e.2)) then _ else _)
    rw [f.map_adj_iff]

  have coord_switch (A : SimpleGraph V) [DecidableRel A.Adj] (τ : V ≃ V) (i : V) (e : V × V) :
      coord (switch A (τ i)) τ e = coord A τ e * (if hit i e then -1 else 1) := by
    classical
    unfold coord hit
    rw [sw_adj]
    simp only [ne_eq, τ.injective.eq_iff]
    by_cases hd : e.1 = e.2
    · have ha : ¬ A.Adj (τ e.1) (τ e.2) := by rw [hd]; simp
      simp [hd]
    · by_cases h1 : e.1 = i <;> by_cases h2 : e.2 = i <;> by_cases h : A.Adj (τ e.1) (τ e.2) <;> simp_all

  have row_switch (M : Finset (V × V)) (A : SimpleGraph V) [DecidableRel A.Adj] (τ : V ≃ V) :
      (∑ i, coeff M (switch A i) τ) = coeff M A τ * ∑ i, incidenceSign M i := by
    classical
    rw [← τ.sum_comp (fun i => coeff M (switch A i) τ), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [coeff, coord_switch, Finset.prod_mul_distrib, incidenceSign]
    rw [← Finset.prod_filter (s := M) (hit i) (fun _ => (-1:ℤ)), Finset.prod_const]

  have deck_coeff (M : Finset (V × V)) :
      orbit M G * (∑ i, incidenceSign M i) = orbit M H * (∑ i, incidenceSign M i) := by
    have h (A : SimpleGraph V) [DecidableRel A.Adj] : (∑ i, orbit M (switch A i)) = orbit M A * ∑ i, incidenceSign M i := by
      unfold orbit
      rw [Finset.sum_comm, Finset.sum_mul]
      exact Finset.sum_congr rfl fun τ _ => row_switch M A τ
    have he : (∑ i, orbit M (switch G i)) = ∑ i, orbit M (switch H i) := by
      rw [← σ.sum_comp (fun i => orbit M (switch H i))]
      exact Finset.sum_congr rfl fun i _ => orbit_iso M (hs i).some
    rw [h, h] at he
    exact he

  have recover (G H : SimpleGraph V) (he : ∀ M, orbit M G = orbit M H)
      (orth : ∀ (x y : V × V → ℤ), (∀ e, x e = 1 ∨ x e = -1) → (∀ e, y e = 1 ∨ y e = -1) →
        (∑ M : Finset (V × V), ∏ e ∈ M, x e * y e) = if x = y then 2^(Fintype.card (V × V)) else 0) : Nonempty (G ≃g H) := by
    classical
    let idV := Equiv.refl V
    let x := coord G idV
    let w : ℤ := 2^(Fintype.card (V × V))
    have hw : 0 < w := by dsimp [w]; positivity
    have sign (A : SimpleGraph V) (τ : V ≃ V) (e : V × V) : coord A τ e = 1 ∨ coord A τ e = -1 := by unfold coord; split <;> simp
    have h (A : SimpleGraph V) : (∑ M, coeff M G idV * orbit M A) = ∑ τ : V ≃ V, if x = coord A τ then w else 0 := by
      simp only [orbit, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro τ _
      simpa only [coeff, Finset.prod_mul_distrib] using orth x (coord A τ) (sign G idV) (sign A τ)
    have hsum := h G
    simp_rw [he] at hsum
    rw [h H] at hsum
    by_contra hn
    have nz (τ : V ≃ V) : x ≠ coord H τ := by
      intro hh
      apply hn
      refine ⟨{toEquiv := τ, map_rel_iff' := ?_}⟩
      intro a b
      have hab := congrFun hh (a,b)
      change (if G.Adj a b then (-1:ℤ) else 1) = (if H.Adj (τ a) (τ b) then -1 else 1) at hab
      change H.Adj (τ a) (τ b) ↔ G.Adj a b
      by_cases h₁ : G.Adj a b <;> by_cases h₂ : H.Adj (τ a) (τ b) <;> simp [h₁,h₂] at hab ⊢
    simp [nz] at hsum
    have hlo : (if x = coord G idV then w else 0) ≤ ∑ τ : V ≃ V, if x = coord G τ then w else 0 :=
      Finset.single_le_sum (f := fun τ => if x = coord G τ then w else 0) (fun τ _ => by split <;> omega) (Finset.mem_univ idV)
    have hxx : x = coord G idV := rfl
    rw [if_pos hxx] at hlo
    omega

  obtain ⟨M,hd⟩ := not_forall.mp (show ¬ ∀ M, orbit M G = orbit M H from
    fun he => hne (recover G H he orthogonal))
  have hz : (∑ i, incidenceSign M i) = 0 := by
    by_contra hn
    exact hd (mul_right_cancel₀ hn (deck_coeff M))
  obtain ⟨hc, hsize⟩ := balanced _ (eigen_sign M) (eigen_prod M) hz
  refine ⟨hc, M, hd, hsize, ?_⟩
  have sub : (Finset.univ.filter fun i => incidenceSign M i = -1) ⊆
      M.image Prod.fst ∪ M.image Prod.snd := by
    intro i hi
    have neg := (Finset.mem_filter.mp hi).2
    by_contra hn
    have he : M.filter (hit i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨hm, ha|ha⟩ := Finset.mem_filter.mp he
      · exact hn (Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨e,hm,ha.1⟩)))
      · exact hn (Finset.mem_union.mpr (.inr (Finset.mem_image.mpr ⟨e,hm,ha.1⟩)))
    norm_num [incidenceSign, he] at neg
  have hbound := (Finset.card_le_card sub).trans
    ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
  omega

end OMA.SwitchWalsh

theorem OMA.solution : OMA.R_opg_switching_reconstruction_conjecture_R3.H1 := by
  intro V _ _ G H _ _ _ hc _ _ hd
  obtain ⟨σ, _, hs⟩ := hd
  by_contra hn
  exact hc (OMA.SwitchWalsh.obstruction G H σ hs hn).1
