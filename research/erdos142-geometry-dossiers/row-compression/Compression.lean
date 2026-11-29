import Mathlib

namespace RowCompression

theorem unique_period (D y : ℝ) (n : ℤ) (hD : 5/4 < D)
    (hy : 0 < y) (hu : y < 9/4) (heq : y = (n : ℝ) * D) : n = 1 := by
  have hpos : 0 < D := by linarith
  have hn : 0 < (n : ℝ) := by by_contra! hn; nlinarith [mul_nonpos_of_nonpos_of_nonneg hn hpos.le]
  have hlo : 0 < n := by exact_mod_cast hn
  by_contra h
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show (2 : ℤ) ≤ n by omega)
  nlinarith [mul_nonneg (sub_nonneg.mpr hn2) hpos.le]

theorem disjoint_lengths (D a b c : ℝ) (hc : 0 < c)
    (h : min D (a+b) ≤ D-c) : a+b+c ≤ D := by
  rcases le_total D (a+b) with hle | hle
  · rw [min_eq_left hle] at h
    linarith
  · rw [min_eq_right hle] at h
    linarith

theorem affine_caps (a s t u x y z : ℝ) (hs : s+t+u=0)
    (hx : x < 1/2+a*s) (hy : y < 1/2+a*t) (hz : z < 1/2+a*u) :
    x+y+z < 3/2 := by
  have h : a*(s+t+u)=0 := by rw [hs, mul_zero]
  linarith only [hx, hy, hz, (show a*s+a*t+a*u=0 by linarith only [h])]

#print axioms unique_period
#print axioms disjoint_lengths
#print axioms affine_caps
end RowCompression
