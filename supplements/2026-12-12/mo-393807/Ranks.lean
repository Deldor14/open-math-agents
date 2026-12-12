import Targets
open Finset Real
namespace Recovery

open scoped Classical
variable {Ω : Type} [Fintype Ω] {n : ℕ}

noncomputable def fiber (Z : Ω → Fin n → ℝ) (i : ℕ) (x : Ω) : Finset Ω :=
  univ.filter fun y => ∀ j : Fin n, j.val < i → Z y j = Z x j

variable (Z : Ω → Fin n → ℝ)

lemma mem_fiber (i : ℕ) (x y : Ω) :
    y ∈ fiber Z i x ↔ ∀ j : Fin n, j.val < i → Z y j = Z x j := by simp [fiber]

lemma count_pos (i : ℕ) (x : Ω) : 0 < ((fiber Z i x).card : ℝ) := by
  exact_mod_cast card_pos.mpr (show (fiber Z i x).Nonempty from
    ⟨x,(mem_fiber Z i x x).mpr fun _ _ => rfl⟩)

noncomputable def rank (i : Fin n) (r : ℝ → ℝ → Prop) (x : Ω) : ℝ :=
  (((fiber Z i x).filter (fun y => r (Z y i) (Z x i))).card : ℝ) / (fiber Z i x).card

lemma rank_unit (i : Fin n) (r : ℝ → ℝ → Prop) (x : Ω) :
    0 ≤ rank Z i r x ∧ rank Z i r x ≤ 1 := by
  unfold rank
  refine ⟨by positivity, (div_le_one (count_pos Z i x)).mpr ?_⟩
  exact_mod_cast card_filter_le _ _

lemma rank_shift (i : Fin n) (x y : Ω)
    (earlier : ∀ j : Fin n, j.val < i.val → Z y j = Z x j)
    (inc : Z x i < Z y i) : rank Z i (· ≤ ·) x ≤ rank Z i (· < ·) y := by
  have eq : fiber Z i y = fiber Z i x := by
    ext z
    rw [mem_fiber,mem_fiber]
    exact ⟨fun h j hj => (h j hj).trans (earlier j hj),
      fun h j hj => (h j hj).trans (earlier j hj).symm⟩
  unfold rank
  rw [eq]
  apply div_le_div_of_nonneg_right _ (count_pos Z i x).le
  apply Nat.cast_le.mpr
  apply card_le_card
  intro z hz
  obtain ⟨hz,hzx⟩ := mem_filter.mp hz
  exact mem_filter.mpr ⟨hz,lt_of_le_of_lt hzx inc⟩

lemma jump (i : Fin n) (x : Ω) :
    rank Z i (· ≤ ·) x - rank Z i (· < ·) x =
      ((fiber Z (i.val+1) x).card : ℝ) / (fiber Z i x).card := by
  let s := (fiber Z i x).filter (fun y => Z y i ≤ Z x i)
  have f : s.filter (fun y => Z y i < Z x i) =
      (fiber Z i x).filter (fun y => Z y i < Z x i) := by
    ext z
    simp only [s,mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.le⟩,h.2⟩⟩
  have g : s.filter (fun y => ¬ Z y i < Z x i) = fiber Z (i.val+1) x := by
    ext z
    simp only [s,mem_filter,mem_fiber,not_lt]
    constructor
    · rintro ⟨⟨h,l⟩,r⟩ j hj
      by_cases ji : j = i
      · subst j; exact le_antisymm l r
      · exact h j (by omega)
    · intro h
      exact ⟨⟨fun j hj => h j (by omega),(h i (by omega)).le⟩,(h i (by omega)).ge⟩
  have H := card_filter_add_card_filter_not (s := s) (fun y => Z y i < Z x i)
  rw [f,g] at H
  unfold rank
  rw [← sub_div]
  congr 1
  change (s.card : ℝ) - _ = _
  rw [← H, Nat.cast_add, add_sub_cancel_left]

end Recovery
