import Mathlib
namespace LeechSection
open scoped RealInnerProductSpace
/-- Fixed dimension, explicit moment assumptions, and the actual hemisphere count. -/
def claim : Prop := ∀ (s : Fin 196560 → EuclideanSpace ℝ (Fin 24)),
  (∀ i, ‖s i‖ = 1) → (∃ p : Equiv.Perm (Fin 196560), ∀ i, s (p i) = -s i) →
  (∀ i j, let x := inner ℝ (s i) (s j)
    x=0 ∨ x^2=1 ∨ x^2=1/16 ∨ x^2=1/4) →
  (∀ u : EuclideanSpace ℝ (Fin 24), ‖u‖=1 →
    let t := fun i => inner ℝ u (s i)
    (∑ i, t i^2) = 8190 ∧ (∑ i, t i^4) = 945 ∧ (∑ i, t i^6) = 675/4 ∧
    (∑ i, t i^8) = 315/8 ∧ (∑ i, t i^10) = 2835/256) →
  ∀ u : EuclideanSpace ℝ (Fin 24), ‖u‖=1 →
    let k := (Finset.univ.filter (fun i => 0 ≤ inner ℝ u (s i))).card
    k ≤ 144855 ∧ (k = 144855 ↔ ∃ j, u=s j)
end LeechSection
