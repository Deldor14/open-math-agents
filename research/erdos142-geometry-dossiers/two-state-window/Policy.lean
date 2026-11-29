import Mathlib

namespace TwoStatePolicy

theorem edge_loss (a b c d : ℝ) (ha : a ≤ d) (hb : b ≤ d) (hc : c ≤ d) :
    a + b + c ≤ 3 * d := by linarith

theorem product_majorant {X : Type*} (T : (X → ℝ) → (X → ℝ))
    (mono : Monotone T) (homog : ∀ a : ℝ, 0 ≤ a → ∀ f : X → ℝ,
      T (fun x => a * f x) = fun x => a * T f x)
    (f h : X → ℝ) (m : ℝ) (hm : 0 ≤ m) (hf : ∀ x, f x  ≤  m * h x) :
    ∀ x, T f x  ≤  m * T h x := by
  have hh : T f  ≤  T (fun x => m * h x) := mono hf
  rw [homog m hm h] at hh
  exact hh

#print axioms edge_loss
#print axioms product_majorant
end TwoStatePolicy
