import Mathlib

/-! Translating the cell of the midpoint moves both other vertices of
an endpoint-rooted triple to their preferred side. Coordinates below
are measured in units of the lattice mesh. -/
namespace Erdos142EndpointCells

theorem forward {i j k xi xj xk y : ℝ}
    (hi₀ : i ≤ xi) (hi₁ : xi ≤ i + 1)
    (hj₀ : j ≤ xj) (hj₁ : xj ≤ j + 1)
    (hk₀ : k ≤ xk) (hk₁ : xk ≤ k + 1)
    (hy₀ : j + |i+k-2*j| + 3 ≤ y)
    (hy₁ : y ≤ j + |i+k-2*j| + 4) :
    0 ≤ y-xj ∧ y-xj ≤ |i+k-2*j|+4 ∧
    0 ≤ 2*y-xi-xk ∧ 2*y-xi-xk ≤ 3*|i+k-2*j|+8 := by
  have a := le_abs_self (i+k-2*j)
  have b := neg_abs_le (i+k-2*j)
  have c := abs_nonneg (i+k-2*j)
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem backward {i j k xi xj xk y : ℝ}
    (hi₀ : i ≤ xi) (hi₁ : xi ≤ i + 1)
    (hj₀ : j ≤ xj) (hj₁ : xj ≤ j + 1)
    (hk₀ : k ≤ xk) (hk₁ : xk ≤ k + 1)
    (hy₀ : j - |i+k-2*j| - 3 ≤ y)
    (hy₁ : y ≤ j - |i+k-2*j| - 2) :
    0 ≤ xj-y ∧ xj-y ≤ |i+k-2*j|+4 ∧
    0 ≤ xk-(2*y-xi) ∧ xk-(2*y-xi) ≤ 3*|i+k-2*j|+8 := by
  have a := le_abs_self (i+k-2*j)
  have b := neg_abs_le (i+k-2*j)
  have c := abs_nonneg (i+k-2*j)
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

#print axioms forward
#print axioms backward
end Erdos142EndpointCells
