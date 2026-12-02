import Mathlib

namespace RectangleAvoidance

theorem step (q p u v z : ℝ) (hq : 0 ≤ q) (hu : 0 ≤ u)
    (hp : p ≤ q * (1-q)^2) (hv : (1-q)^2*u ≤ v)
    (hz : v-p*u ≤ z) : (1-q)*v ≤ z := by
  have h₁ := mul_le_mul_of_nonneg_right hp hu
  have h₂ := mul_le_mul_of_nonneg_left hv hq
  nlinarith

theorem survival (s : ℕ → ℝ) (q p : ℝ) (hq : 0 ≤ q) (hq' : q < 1)
    (hp : p ≤ q*(1-q)^2) (nonneg : ∀ n, 0 ≤ s n)
    (first : (1-q)*s 0 ≤ s 1) (second : (1-q)*s 1 ≤ s 2)
    (avoid : ∀ n, s (n+2)-p*s n ≤ s (n+3)) :
    ∀ n, (1-q)*s n ≤ s (n+1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact first
    | 1 => exact second
    | k+2 =>
      have h₀ := ih k (by omega)
      have h₁ := ih (k+1) (by omega)
      have h₂ := mul_le_mul_of_nonneg_left h₀ (show 0 ≤ 1-q by linarith)
      apply step q p (s k) (s (k+2)) (s (k+3)) hq (nonneg k) hp _ (avoid k)
      nlinarith

#print axioms survival
end RectangleAvoidance
