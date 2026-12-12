import Targets
open OMA.S_mo_393807
namespace Recovery

def Need (n K : ℕ) : Prop :=
  ∀ k : ℕ, ∀ M : Fin k → Matrix (Fin n) (Fin n) ℝ,
      (∀ t, IsInput (M t)) →
      (∀ i : Fin n, outputMat i ∈ Submodule.span ℝ (Set.range M)) → K ≤ k

def FiniteBounds : Prop :=
  Need 8 13 ∧ Need 16 31 ∧ Need 32 70 ∧ Need 64 160 ∧ Need 128 359 ∧
  Need 256 798 ∧ Need 512 1760 ∧ Need 1024 3851

end Recovery
