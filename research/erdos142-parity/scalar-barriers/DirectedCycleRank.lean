import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! A set of words with no distinct pair related in every coordinate by
staying put or moving to a prescribed successor has bounded cardinality.
The proof factors the matrix on those words through a smaller grid. -/

namespace Erdos142DirectedCycleRank
open Finset

private def delta {α : Type*} [DecidableEq α] (x y : α) : ℚ := if x=y then 1 else 0

/-- Recover a row, relative to a base row, from the columns other than base. -/
private theorem row_expansion {α : Type*} [Fintype α] [DecidableEq α] (base x y : α) :
    (∑ k : {j : α // j≠base}, delta x k.val * (delta k.val y-delta base y)) =
      delta x y-delta base y := by
  by_cases h : x=base
  · subst x
    rw [sub_self]
    exact sum_eq_zero fun k _ => by simp [delta,Ne.symm k.property]
  · let j : {k : α // k≠base} := ⟨x,h⟩
    rw [sum_eq_single j]
    · simp [j,delta]
    · intro k _ hj
      have h' : x≠k.val := fun eq => hj (Subtype.ext eq.symm)
      simp [delta,h']
    · simp

private theorem coordinate_factor {α : Type*} [Fintype α] [DecidableEq α]
    (base x x' y : α) :
    (∑ k : {j : α // j≠base},
      (delta x k.val-delta x' k.val) * (delta k.val y-delta base y)) =
      delta x y-delta x' y := by
  simp only [sub_mul,sum_sub_distrib,row_expansion]
  ring

/-- In particular this applies to coordinate cycles of lengths p_i ≥ 2.
The directed separation is imposed for each ordered pair of distinct words. -/
theorem fibre_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {V : ι → Type*} [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (base : ∀ i, V i) (succ : ∀ i, V i → V i) (moves : ∀ i x, succ i x ≠ x)
    (S : Finset (∀ i, V i))
    (separated : ∀ x∈S, ∀ y∈S, x≠y → ∃ i, x i ≠ y i ∧ succ i (x i) ≠ y i) :
    S.card ≤ ∏ i, (Fintype.card (V i) - 1) := by
  classical
  let W := ∀ i, {z : V i // z≠base i}
  let left : Matrix (↥S) W ℚ := fun x q =>
    ∏ i, (delta (x.val i) (q i).val - delta (succ i (x.val i)) (q i).val)
  let right : Matrix W (↥S) ℚ := fun q y =>
    ∏ i, (delta (q i).val (y.val i) - delta (base i) (y.val i))
  have identity : left * right = 1 := by
    ext x y
    calc
      (left * right) x y = ∑ q : W, ∏ i,
          (delta (x.val i) (q i).val-delta (succ i (x.val i)) (q i).val) *
            (delta (q i).val (y.val i)-delta (base i) (y.val i)) := by
        change (∑ q : W, left x q * right q y) = _
        simp only [left,right,prod_mul_distrib]
      _ = ∏ i, ∑ k : {z : V i // z≠base i},
          (delta (x.val i) k.val-delta (succ i (x.val i)) k.val) *
            (delta k.val (y.val i)-delta (base i) (y.val i)) :=
        (Fintype.prod_sum (fun (i : ι) (k : {z : V i // z≠base i}) =>
          (delta (x.val i) k.val-delta (succ i (x.val i)) k.val) *
            (delta k.val (y.val i)-delta (base i) (y.val i)))).symm
      _ = ∏ i, (delta (x.val i) (y.val i) - delta (succ i (x.val i)) (y.val i)) := by
        simp only [coordinate_factor]
      _ = (1 : Matrix (↥S) (↥S) ℚ) x y := by
        by_cases h : x=y
        · subst y
          simp [delta,moves]
        · obtain ⟨i,h₁,h₂⟩ := separated x.val x.property y.val y.property (fun eq => h (Subtype.ext eq))
          rw [Matrix.one_apply_ne h]
          exact prod_eq_zero (mem_univ i) (by simp [delta,h₁,h₂])
  have bound := (Matrix.rank_mul_le_left left right).trans left.rank_le_card_width
  rw [identity,Matrix.rank_one,Fintype.card_coe] at bound
  calc
    S.card ≤ Fintype.card W := bound
    _ = ∏ i, (Fintype.card (V i) - 1) := by
      dsimp only [W]
      rw [Fintype.card_pi]
      exact prod_congr rfl fun i _ => by
        rw [Fintype.card_subtype_compl (fun z : V i => z=base i),Fintype.card_subtype_eq]

#print axioms fibre_bound
end Erdos142DirectedCycleRank
