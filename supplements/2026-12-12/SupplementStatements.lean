import OMAStatements.S_oeis_a110312

open OMA.S_oeis_a110312 Metric MeasureTheory Set
namespace OMA.Verification
noncomputable section

def disks : Prop := ∀ {n : ℕ}, (n = 3 ∨ 5 ≤ n) → ∀ {s : ℝ}, 0 < s →
  volume (regularPolygon n) = volume (square s) →
  ∃ r > (0 : ℝ), ∀ (pieces : Fin 3 → Set P) (motions : Fin 3 → P ≃ᵢ P),
    (⋃ i, pieces i) = regularPolygon n → (⋃ i, motions i '' pieces i) = square s →
    ∀ i, ∃ center : P, ball center r ⊆ pieces i

def noPair : Prop := ∀ {n : ℕ}, (n=3 ∨ 5 ≤ n) → ∀ {s : ℝ}, 0<s →
  volume (regularPolygon n) = volume (square s) →
  ∀ (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P),
    (⋃ i,C i) = regularPolygon n → (⋃ i,g i '' C i) = square s → False

end
end OMA.Verification
