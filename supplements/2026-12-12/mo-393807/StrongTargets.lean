import Targets
open OMA.S_mo_393807
namespace Recovery

def StrongBound : Prop :=
  ∀ (n k : ℕ), 2 ≤ n →
    ∀ M : Fin k → Matrix (Fin n) (Fin n) ℝ,
      (∀ t, IsInput (M t)) →
      (∀ i : Fin n, outputMat i ∈ Submodule.span ℝ (Set.range M)) →
      let t := Real.exp ((k : ℝ) * Real.log 2 / n)
      9*(n : ℝ) ≤ 4*t^2 * (t - 1) ∧ (n : ℝ) * Real.log (9*n/4) ≤ 3 * k * Real.log 2

def StrongCode : Prop :=
  ∀ (n k : ℕ), 2 ≤ n → ∀ (C : Fin n → Fin k → ℝ)
      (a : Fin n → Fin n → Fin k → ℝ),
    (∀ i j t, a i j t = -1 ∨ a i j t = 0 ∨ a i j t = 1) →
    (∀ i j l t, a i j t ≠ 0 → a i l t ≠ 0 → j = l) →
    (∀ i j l, ∑ t, C l t * a i j t = if i = l then 1 else 0) →
    let t := Real.exp ((k : ℝ) * Real.log 2 / n)
    9*(n : ℝ) ≤ 4*t^2 * (t - 1)

end Recovery
