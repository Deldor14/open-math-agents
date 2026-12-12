import Guard
import PolygonGap
import SupplementStatements

open OMA.S_oeis_a110312 Metric MeasureTheory Set
namespace OMA.Verification
noncomputable section
#oma_guard proof OMA.Opposite.noOverlappingPair OMA.Verification.noPair
#oma_guard proof OMA.PolygonGap.threePieceDisk OMA.Verification.disks

example {s : ℝ} (hs : 0 < s)
    (h : volume (regularPolygon 8) = volume (square s)) :
    ∃ r > (0 : ℝ), ∀ (C : Fin 3 → Set P) (g : Fin 3 → P ≃ᵢ P),
      (⋃ i, C i) = regularPolygon 8 → (⋃ i, g i '' C i) = square s →
      ∀ i, ∃ x : P, ball x r ⊆ C i :=
  OMA.PolygonGap.threePieceDisk (Or.inr (by decide)) hs h

#print axioms OMA.Opposite.noOverlappingPair
#print axioms OMA.Opposite.missedPoint
#print axioms OMA.MotionFilter.oneChoice
#print axioms OMA.MotionCompact.finiteTests
#print axioms OMA.MotionCompact.uniformGap
#print axioms OMA.PolygonGap.threePieceDisk
end
end OMA.Verification
