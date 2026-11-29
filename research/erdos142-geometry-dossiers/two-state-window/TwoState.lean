import Mathlib
namespace TwoStateWindow

theorem triple_memory (g e s₁ s₂ s₃ t₁ t₂ t₃ : ℝ)
    (hs : s₁+s₂+s₃=0) (ht : t₁+t₂+t₃=0) :
    (g*s₁+e*t₁)+(g*s₂+e*t₂)+(g*s₃+e*t₃)=0 := by
  linear_combination g*hs+e*ht

theorem carry_memory (g e s₁ s₂ s₃ t₁ t₂ t₃ : ℝ)
    (hs : s₁+s₃=2*s₂) (ht : t₁+t₃=2*t₂) :
    (g*s₁+e*t₁)+(g*s₃+e*t₃)-2*(g*s₂+e*t₂)=0 := by
  linear_combination g*hs+e*ht

theorem contraction : |(-339/2000:ℝ)|+4*|(-7/8000:ℝ)| ≤ 1/4 := by norm_num

theorem tail_state (s : ℝ) (h : (-3 : ℝ) / 8 ≤ s) (k : s ≤ 5 / 8) :
    (-5 : ℝ) / 4 ≤ -2*s ∧ -2*s ≤ 3/4 := by constructor <;> linarith
#print axioms triple_memory
#print axioms carry_memory
#print axioms contraction
#print axioms tail_state
end TwoStateWindow
