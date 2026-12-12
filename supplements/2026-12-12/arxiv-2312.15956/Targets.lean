import Mathlib.Combinatorics.SimpleGraph.Extremal.TuranDensity
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.RingTheory.Algebraic.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Data.Fin.Embedding
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
open Filter
open scoped Topology
namespace RainbowTargets

def simultaneous : Prop :=
  ∀ (k n N : ℕ), 2 ≤ n → n ≤ N → ∀ G : Fin k → SimpleGraph (Fin N),
    ∃ p : Fin n ↪ Fin N,
      ∑ i, ((((G i).comap p).edgeSet.ncard : ℝ) / n.choose 2 -
        ((G i).edgeSet.ncard : ℝ) / N.choose 2)^2 ≤
        4 * (k:ℝ) / n - 4 * (k:ℝ) / N

def limit_exists : Prop :=
  ∀ {v m : ℕ} (left right : Fin m → Fin v),
    0 < m → (∀ e, left e ≠ right e) → ∀ k : ℕ, 0 < k →
    ∃ L : ℝ, Tendsto (fun n : ℕ =>
      ((sSup {r : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
        ¬ (∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
          ∀ e, (G (color e)).Adj (place (left e)) (place (right e))) ∧
        ∀ i, r ≤ (G i).edgeSet.ncard} : ℕ) : ℝ) / n.choose 2) atTop (𝓝 L)
end RainbowTargets
