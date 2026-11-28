import Mathlib

/-! Rounding and the two logarithmic comparisons for the three-term negative moment.
Here `t = log q`, `d = log (q / R(q))` and the moment order is `2 - ε`. -/

namespace Erdos142CriticalMoment

noncomputable def cells (t d : ℝ) : ℕ := ⌈Real.exp (2 * t + 4 * d)⌉₊

theorem cells_at_log {q : ℝ} (hq : 0 < q) (d : ℝ) :
    cells (Real.log q) d = ⌈q ^ 2 * Real.exp (4 * d)⌉₊ := by
  simp only [cells, Real.exp_add, two_mul, Real.exp_log hq, sq]

theorem log_cells {t d : ℝ} (ht : 0 ≤ t) (hd : 0 ≤ d) :
    2 * t + 4 * d ≤ Real.log (cells t d : ℝ) ∧
      Real.log (cells t d : ℝ) ≤ 2 * t + 4 * d + 1 := by
  let x := 2 * t + 4 * d
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have hp := Real.exp_pos x
  have hc : Real.exp x ≤ (cells t d : ℝ) := Nat.le_ceil _
  constructor
  · simpa only [Real.log_exp] using Real.log_le_log hp hc
  · apply (Real.log_le_iff_le_exp (hp.trans_le hc)).2
    change (⌈Real.exp x⌉₊ : ℝ) ≤ Real.exp (x + 1)
    rw [Real.exp_add x 1]
    have hround := (Nat.ceil_lt_add_one hp.le).le
    have h1 := Real.one_le_exp_iff.mpr hx
    have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    linarith only [hround, h1, mul_le_mul_of_nonneg_left h2 hp.le]

/-- The two margins remaining respectively for the density test and for the lower
energy test, with `K` the constant subtracted from the Roth deficit. -/
theorem lower_margins {t d K C ε : ℝ} (ht : 0 < t) (hd : 0 ≤ d) (hK : 0 ≤ K)
    (hquad : d ^ 2 ≤ C * t) (hε : ε * t = d - K) (hpos : 0 ≤ ε)
    (hsmall : ε ≤ 1 / 2) :
    K - 2 * C - 1 / 4 ≤ d - ε * Real.log (cells t d : ℝ) / 2 ∧
      d + 3 * K - 6 * C ≤ (1 - 3 * ε / 2) * Real.log (cells t d : ℝ) - 2 * t := by
  have hed : ε * d ≤ C := by
    by_contra! h
    have hid : ε * d * t = d * (d - K) := by rw [← hε]; ring
    nlinarith only [mul_lt_mul_of_pos_right h ht, hid, hquad, mul_nonneg hd hK]
  obtain ⟨hl, hu⟩ := log_cells ht.le hd
  have hcoef : 0 ≤ 1 - 3 * ε / 2 := by linarith
  constructor
  · nlinarith only [mul_le_mul_of_nonneg_left hu hpos, hε, hed, hsmall]
  · nlinarith only [mul_le_mul_of_nonneg_left hl hcoef, hε, hed]

/-- Here `value` is the logarithm of the normalized moment, `required` the
density constant, and `loss` the logarithmic loss in the counting estimate. -/
theorem lower_threshold {t d K C ε required loss value : ℝ}
    (ht : 0 < t) (hd : 0 ≤ d) (hK : 0 ≤ K) (hquad : d ^ 2 ≤ C * t)
    (hε : ε * t = d - K) (hpos : 0 ≤ ε) (hsmall : ε ≤ 1 / 2)
    (density : required ≤ K - 2 * C - 1 / 4) (energy : loss < d + 3 * K - 6 * C)
    (count : required ≤ d - ε * Real.log (cells t d : ℝ) / 2 →
      (1 - 3 * ε / 2) * Real.log (cells t d : ℝ) - t - loss ≤ value) :
    t < value := by
  obtain ⟨h₁, h₂⟩ := lower_margins ht hd hK hquad hε hpos hsmall
  linarith only [count (density.trans h₁), h₂, energy]

/-- For the digit measure, `ratioLog` bounds the log of the ratio of successive
terms. Once that ratio is at most one half, `bound` is the logarithmic estimate
after summing the series. -/
theorem upper_threshold {t d K ε ratioLog seriesCost totalCost value : ℝ}
    (hd : 0 ≤ d) (hε : ε * t = 2 * d + K)
    (ratio : ratioLog ≤ seriesCost + 2 * d - ε * t)
    (converges : seriesCost + Real.log 2 ≤ K) (cost : totalCost < K)
    (bound : ratioLog ≤ -Real.log 2 → value ≤ t + d - ε * t + totalCost) :
    value < t := by
  have hratio : ratioLog ≤ -Real.log 2 := by linarith
  linarith only [bound hratio, hε, hd, cost]

#print axioms lower_threshold
#print axioms upper_threshold
#print axioms cells_at_log

end Erdos142CriticalMoment
