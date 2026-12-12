import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/- Original definitions by @max-otc, statement blob 7e68e2f1bbcb035df066fd0146b007bf27ff47f6. -/
namespace OMA.S_mo_393807

/-- An input matrix: every entry is in `{-1, 0, 1}` and each row has at most one nonzero entry. -/
def IsInput {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ i j, M i j = -1 ∨ M i j = 0 ∨ M i j = 1) ∧
  (∀ i j j', M i j ≠ 0 → M i j' ≠ 0 → j = j')

/-- The `i`-th output matrix: row `i` is all ones, all other entries are zero. -/
def outputMat {n : ℕ} (i : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r _ => if r = i then 1 else 0

end OMA.S_mo_393807

open OMA.S_mo_393807
namespace Recovery

def SignedBound : Prop :=
  ∀ (n k : ℕ), 2 ≤ n →
    ∀ M : Fin k → Matrix (Fin n) (Fin n) ℝ,
      (∀ t, IsInput (M t)) →
      (∀ i : Fin n, outputMat i ∈ Submodule.span ℝ (Set.range M)) →
      let t := Real.exp ((k : ℝ) * Real.log 2 / n)
      (n : ℝ) ≤ t^2 * (t - 1) ∧ (n : ℝ) * Real.log n ≤ 3 * k * Real.log 2

def CodeBound : Prop :=
  ∀ (n k : ℕ), 2 ≤ n → ∀ (C : Fin n → Fin k → ℝ)
      (a : Fin n → Fin n → Fin k → ℝ),
    (∀ i j t, a i j t = -1 ∨ a i j t = 0 ∨ a i j t = 1) →
    (∀ i j l t, a i j t ≠ 0 → a i l t ≠ 0 → j = l) →
    (∀ i j l, ∑ t, C l t * a i j t = if i = l then 1 else 0) →
    let t := Real.exp ((k : ℝ) * Real.log 2 / n)
    (n : ℝ) ≤ t^2 * (t - 1)

end Recovery
