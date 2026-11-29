import Mathlib

namespace ProjectedLift

def lerp (p a b : ℝ) := (1-p)*a+p*b

theorem round_one (p q r a A b B c C : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (ht : p+q+r=1) (h₁ : 1 ≤ A+b+c) (h₂ : 1 ≤ a+B+c) (h₃ : 1 ≤ a+b+C) :
    1 ≤ lerp p a A + lerp q b B + lerp r c C := by
  have id : lerp p a A + lerp q b B + lerp r c C =
      p*(A+b+c)+q*(a+B+c)+r*(a+b+C) := by
    unfold lerp
    linear_combination -(a+b+c)*ht
  rw [id]
  nlinarith [mul_nonneg hp (sub_nonneg.mpr h₁),mul_nonneg hq (sub_nonneg.mpr h₂),
    mul_nonneg hr (sub_nonneg.mpr h₃)]

theorem round_two (p q r a A b B c C : ℝ) (hp : p ≤ 1) (hq : q ≤ 1) (hr : r ≤ 1)
    (ht : p+q+r=2) (h₁ : 1 ≤ a+B+C) (h₂ : 1 ≤ A+b+C) (h₃ : 1 ≤ A+B+c) :
    1 ≤ lerp p a A + lerp q b B + lerp r c C := by
  have h := round_one (1-p) (1-q) (1-r) A a B b C c (by linarith) (by linarith)
    (by linarith) (by linarith) h₁ h₂ h₃
  unfold lerp at *
  linarith

theorem separated_product {m : ℕ} (a b c : Fin m → ℝ)
    (ha : ∑ i, a i < (m:ℝ)/3) (hb : ∑ i, b i < (m:ℝ)/3)
    (hc : ∑ i, c i < (m:ℝ)/3) : ¬ ∀ i, 1 ≤ a i+b i+c i := by
  intro h
  have hl := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at hl
  linarith

theorem mixable_bound (p q : ℝ) (h : 2*p+q≤2) : p/2+q/4≤1/2 := by linarith

#print axioms round_one
#print axioms round_two
#print axioms separated_product
#print axioms mixable_bound
end ProjectedLift
