import Targets
open OMA.S_mo_355481
def NearFeedback : Prop :=
  ∀ (n : ℕ) (A : ArcSet n) (k : ℝ), 1 ≤ k →
    (∀ l : ℕ, HasCycleOfLength A l → (A.card : ℝ) ≤ k * (l : ℝ)) →
    ∃ X : ArcSet n, X ⊆ A ∧ (∀ l, ¬ HasCycleOfLength (A \ X) l) ∧
      (X.card : ℝ) ≤ 80 * k * Real.log (10*k) * (1 + Real.log (Real.log (10*k)))
