import Mathlib

namespace Erdos142CompactOptimizer

/-- Pointwise complementary slackness gives the positive-part equation, including at zeros. -/
theorem obstacle {f q E : ℝ} (hf : 0 ≤ f) (hbound : E ≤ f^2 + q)
    (hcomp : f * (f^2 + q - E) = 0) : f^2 = max (E-q) 0 := by
  rcases mul_eq_zero.mp hcomp with h | h
  · subst f
    simp at hbound ⊢
    exact hbound
  · have heq : E-q = f^2 := by linarith
    rw [heq, max_eq_left (sq_nonneg f)]

/-- Multiplying the obstacle equation by its nonnegative solution removes the cutoff. -/
theorem mass_identity {u q : ℝ} (hu : 0 ≤ u) (h : u^2 = max (1-q) 0) :
    u^3 + u*q = u := by
  by_cases hq : 0 ≤ 1-q
  · rw [max_eq_left hq] at h
    nlinarith [congrArg (fun s : ℝ => u*s) h]
  · rw [max_eq_right (le_of_lt (lt_of_not_ge hq))] at h
    have : u = 0 := by nlinarith
    simp [this]

/-- Jensen remainder for conditioning a cubic; the linear term integrates to zero. -/
theorem cubic_remainder {f g : ℝ} (hf : 0 ≤ f) (hg : 0 ≤ g) :
    f^3-g^3-3*g^2*(f-g) = (f-g)^2*(f+2*g) ∧
    |f-g|^3 ≤ (f-g)^2*(f+2*g) := by
  constructor
  · ring
  · have h : |f-g| ≤ f+2*g := abs_le.mpr ⟨by linarith, by linarith⟩
    calc
      |f-g|^3 = (f-g)^2 * |f-g| := by rw [pow_succ, sq_abs]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- The two-frequency circle trial has a strict advantage precisely above 56/3. -/
theorem trial_cutoff (N : ℝ) :
    209/125 + N*(241/250) < 1+N ↔ 56/3 < N := by
  constructor <;> intro h <;> linarith

/-- A lower bound for one radius band's contribution to the integral over log radius. -/
theorem band_charge {ell band N t : ℝ} (hN : 0 < N) (ht : 0 < t)
    (h₁ : t^2/(2*N^2) ≤ ell) (h₂ : 1/(8*t^2) ≤ band) :
    1/(16*N^2) ≤ ell*band := by
  calc
    1/(16*N^2) = (t^2/(2*N^2))*(1/(8*t^2)) := by field_simp; ring
    _ ≤ ell*band := mul_le_mul h₁ h₂ (by positivity) (le_trans (by positivity) h₁)

/-- A finite prefix of disjoint charged intervals bounds the number of selected directions. -/
theorem prefix_bound {n : ℕ} {N W : ℝ} (hN : 0 < N) (cost : Fin n → ℝ)
    (step : ∀ i, 1/(16*N^2) ≤ cost i) (total : ∑ i, cost i ≤ W) :
    (n : ℝ) ≤ 16*N^2*W := by
  have hs := Finset.sum_le_sum (s := Finset.univ) (fun i _ => step i)
  have h : (n : ℝ) * (1/(16*N^2)) ≤ W := by simpa using hs.trans total
  have hp : 0 < 16*N^2 := by positivity
  rw [← mul_one_div] at *
  field_simp at h
  linarith

/-- Thinning three sites: a bound on the entire product, also for repeated sites. -/
theorem thinning_product {a b c t : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hc : 0 ≤ c) (hc' : c ≤ 1) (ht : 0 ≤ t) :
    (1-t*a)*(1-t*b)*(1-t*c) ≤ 1-t*(1-t)*(a+b+c) := by
  have hpair : 0 ≤ a+b+c-(a*b+b*c+c*a) := by
    nlinarith [mul_nonneg ha (sub_nonneg.mpr hb'), mul_nonneg hb (sub_nonneg.mpr hc'),
      mul_nonneg hc (sub_nonneg.mpr ha')]
  nlinarith [mul_nonneg (sq_nonneg t) hpair,
    mul_nonneg (mul_nonneg (mul_nonneg ha hb) hc) (pow_nonneg ht 3)]

end Erdos142CompactOptimizer

#print axioms Erdos142CompactOptimizer.obstacle
#print axioms Erdos142CompactOptimizer.mass_identity
#print axioms Erdos142CompactOptimizer.cubic_remainder
#print axioms Erdos142CompactOptimizer.trial_cutoff
#print axioms Erdos142CompactOptimizer.band_charge
#print axioms Erdos142CompactOptimizer.prefix_bound
#print axioms Erdos142CompactOptimizer.thinning_product
