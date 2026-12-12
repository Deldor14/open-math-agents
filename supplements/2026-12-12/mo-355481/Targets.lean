import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
namespace OMA.S_mo_355481

abbrev ArcSet (n : ℕ) := Finset (Fin n × Fin n)

def HasCycleOfLength {n : ℕ} (A : ArcSet n) (l : ℕ) : Prop :=
  ∃ t : ℕ, l = t + 1 ∧
    ∃ v : Fin (t + 1) ↪ Fin n, ∀ i : Fin (t + 1), (v i, v (i + 1)) ∈ A

end OMA.S_mo_355481


open OMA.S_mo_355481
def QuadraticFeedback : Prop :=
  ∀ (n : ℕ) (A : ArcSet n) (k : ℝ), 1 ≤ k →
    (∀ l : ℕ, HasCycleOfLength A l → (A.card : ℝ) ≤ k * (l : ℝ)) →
    ∃ X : ArcSet n, X ⊆ A ∧ (∀ l, ¬ HasCycleOfLength (A \ X) l) ∧
      (X.card : ℝ) ≤ 64 * k^2
