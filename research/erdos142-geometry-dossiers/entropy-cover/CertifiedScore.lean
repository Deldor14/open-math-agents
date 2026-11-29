import Mathlib

namespace CertifiedScore

theorem admissibility (s₁ s₂ s₃ u₁ u₂ h : ℝ)
    (hu : u₁ + u₂ = h) (h₁ : s₁ < 12294 + 4078*u₁)
    (h₂ : s₂ < 12294 + 4078*u₂) (h₃ : s₃ < 16372 - 4078*h) :
    s₁+s₂+s₃ < 10*4096 := by linarith

theorem constant_sum (t : ℝ) : t+(t+1/2)+(1-2*t)=3/2 := by ring

theorem ceiling_monotonic (a b : ℝ) (hab : 4*b ≤ a) (m n : ℕ) (hmn : m ≤ n) :
    ((m:ℝ)*a+b)/(4*m+1) ≤ ((n:ℝ)*a+b)/(4*n+1) := by
  have hn : (m:ℝ) ≤ n := by exact_mod_cast hmn
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr hab)]

#print axioms admissibility
#print axioms constant_sum
#print axioms ceiling_monotonic
end CertifiedScore
