import Targets
import Mathlib.Tactic.Linarith

/-! Discretization by flooring, following @s-sergenton-boop's note #1635640.
Count horizontal slices directly. Area saturation forces each row to be full.
Independent Lean proof by @Deldor14 for MO 332294. -/
namespace Tiling
open Finset OMA.S_mo_332294

def width (S : Finset ℕ) (y : ℕ → ℕ) (h : ℕ) : ℕ :=
  ∑ i ∈ S, if y i ≤ h ∧ h < y i+i then i else 0

private lemma slice_le (S : Finset ℕ) (x y : ℕ → ℕ) (W : ℕ)
    (bound : ∀ i ∈ S, x i + i ≤ W)
    (sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      x i + i ≤ x j ∨ x j + j ≤ x i ∨ y i + i ≤ y j ∨ y j + j ≤ y i)
    (h : ℕ) : width S y h ≤ W := by
  let R := S.filter fun i => y i ≤ h ∧ h < y i+i
  let X := fun i => Ico (x i) (x i+i)
  have dis : (R : Set ℕ).PairwiseDisjoint X := by
    intro i hi j hj ne
    obtain ⟨a,ai,bi⟩ := mem_filter.mp hi
    obtain ⟨b,aj,bj⟩ := mem_filter.mp hj
    have d := sep i a j b ne
    apply Finset.disjoint_left.mpr
    intro k hk he
    have p := mem_Ico.mp hk
    have q := mem_Ico.mp he
    omega
  have sub : R.biUnion X ⊆ range W := by
    intro k hk
    obtain ⟨i,hi,hu⟩ := mem_biUnion.mp hk
    exact mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hu).2 (bound i (mem_filter.mp hi).1))
  have c := card_le_card sub
  rw [card_range,card_biUnion dis] at c
  rw [width,← sum_filter]
  simpa [R,X] using c

private lemma area (S : Finset ℕ) (y : ℕ → ℕ) (H : ℕ)
    (fit : ∀ i ∈ S, y i+i ≤ H) :
    ∑ h ∈ range H, width S y h = ∑ i ∈ S, i^2 := by
  unfold width
  rw [sum_comm]
  apply sum_congr rfl
  intro i hi
  have eq : (range H).filter (fun h => y i ≤ h ∧ h < y i+i) = Ico (y i) (y i+i) := by
    ext h
    simp only [mem_filter,mem_range,mem_Ico]
    have := fit i hi
    omega
  rw [← sum_filter,eq]
  simp [sq]

theorem rows (S : Finset ℕ) (tiles : Tiles S) :
    ∃ (W H : ℕ) (y : ℕ → ℕ), 0 < W ∧ 0 < H ∧
      (∀ i ∈ S, y i+i ≤ H) ∧ (∀ h < H, width S y h = W) := by
  obtain ⟨a,b,x,y,ha,hb,box,apart,full⟩ := tiles
  let X := fun i => ⌊x i⌋₊
  let Y := fun i => ⌊y i⌋₊
  let W := ⌊a⌋₊
  let H := ⌊b⌋₊
  have round (t u : ℝ) (i : ℕ) (ht : 0 ≤ t) (h : t+i ≤ u) : ⌊t⌋₊+i ≤ ⌊u⌋₊ := by
    rw [← Nat.floor_add_natCast ht]
    exact Nat.floor_mono h
  have bx : ∀ i ∈ S, X i+i ≤ W :=
    fun i hi => round _ _ i (box i hi).1 (box i hi).2.1
  have by' : ∀ i ∈ S, Y i+i ≤ H :=
    fun i hi => round _ _ i (box i hi).2.2.1 (box i hi).2.2.2
  have sep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      X i+i ≤ X j ∨ X j+j ≤ X i ∨ Y i+i ≤ Y j ∨ Y j+j ≤ Y i := by
    intro i hi j hj ne
    rcases apart i hi j hj ne with t|t|t|t
    · exact .inl (round _ _ _ (box i hi).1 t)
    · exact .inr (.inl (round _ _ _ (box j hj).1 t))
    · exact .inr (.inr (.inl (round _ _ _ (box i hi).2.2.1 t)))
    · exact .inr (.inr (.inr (round _ _ _ (box j hj).2.2.1 t)))
  have total : H * W ≤ ∑ i ∈ S, i^2 := by
    have t : (H : ℝ) * W ≤ ∑ i ∈ S, (i : ℝ)^2 := by
      rw [full,mul_comm]
      exact mul_le_mul (Nat.floor_le ha.le) (Nat.floor_le hb.le) (Nat.cast_nonneg _) ha.le
    exact_mod_cast t
  have pos : 0 < H * W := by
    have t : (0 : ℝ) < ∑ i ∈ S, (i : ℝ)^2 := full.symm ▸ mul_pos ha hb
    have p : 0 < ∑ i ∈ S, i^2 := by exact_mod_cast t
    rw [← area S Y H by'] at p
    have q := sum_le_sum (s := range H) (fun h _ => slice_le S X Y W bx sep h)
    simpa using p.trans_le q
  have pw := Nat.pos_of_mul_pos_left pos
  have ph := Nat.pos_of_mul_pos_right pos
  refine ⟨W,H,Y,pw,ph,by',?_⟩
  have l : ∀ h ∈ range H, width S Y h ≤ W := fun h _ => slice_le S X Y W bx sep h
  intro h hh
  refine (sum_eq_sum_iff_of_le l).mp ?_ h (mem_range.mpr hh)
  apply le_antisymm (sum_le_sum l)
  rw [area S Y H by']
  simpa using total
end Tiling
