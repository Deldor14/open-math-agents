import Layers
namespace ReverseBall
open Real

lemma log_two_lb : (1:ℝ)/2 ≤ log 2 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2⁻¹)
  rw [Real.log_inv] at h
  norm_num at h
  linarith

lemma scale {M u : ℝ} (hu : 0 < u) (h : 2*u ≤ M) :
    1/2 ≤ log M - log u := by
  have := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by norm_num) hu.ne'] at this
  linarith [log_two_lb]

lemma drop_log {M u v z a : ℝ} (hu : 0 < u) (hv : u ≤ v) (half : 2*v ≤ M)
    (bound : log M - log u ≤ z) (ha : 0 < a) (small : a*z ≤ 1)
    (fast : a * (u * (log M - log u)) ≤ v-u ∨
            a * (v * (log M - log v)) ≤ v-u) :
    a/4 ≤ log (log M - log u) - log (log M - log v) := by
  have hv0 := hu.trans_le hv
  have X := scale hu (show 2*u ≤ M by linarith)
  have Y := scale hv0 half
  have ratio : u * (log v - log u) ≤ v-u := by
    have := Real.log_le_sub_one_of_pos (div_pos hv0 hu)
    rw [Real.log_div hv0.ne' hu.ne'] at this
    have c := mul_le_mul_of_nonneg_left this hu.le
    rw [mul_sub u (v/u) 1,mul_div_cancel₀ _ hu.ne',mul_one] at c
    exact c
  have cmp : u * (log M - log u) ≤ 2 * (v * (log M - log v)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr Y)]
  have step : a/2 * (log M - log u) ≤ v/u - 1 := by
    rw [le_sub_iff_add_le,le_div_iff₀ hu]
    rcases fast with h|h
    · nlinarith [mul_nonneg ha.le (mul_nonneg hu.le (by linarith : 0 ≤ log M - log u))]
    · nlinarith [mul_le_mul_of_nonneg_left cmp ha.le]
  have delta : a/4 * (log M - log u) ≤ log v - log u := by
    let x := a/2 * (log M - log u)
    have hx : 0 ≤ x := by unfold x; exact mul_nonneg (by positivity) (by linarith)
    have hx1 : x ≤ 1 := by unfold x; nlinarith
    have hh := Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith : 0 < 1+x))
    rw [Real.log_inv] at hh
    have b : (1+x)⁻¹ ≤ 1-x/2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith : 0 < 1+x)]
      nlinarith
    have e : 1+x ≤ v/u := by unfold x; linarith
    have hlog := Real.log_le_log (by linarith : 0 < 1+x) e
    rw [Real.log_div hv0.ne' hu.ne'] at hlog
    have : x/2 ≤ log v - log u := by linarith
    unfold x at this
    linarith
  have hx : 0 < log M - log u := by linarith
  have hy : 0 < log M - log v := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div hy.ne' hx.ne'] at h
  have b : (log M - log v) / (log M - log u) ≤ 1-a/4 := by
    rw [div_le_iff₀ hx]
    linarith
  linarith
end ReverseBall

namespace ReverseBall
open Real

lemma no_fast {M z a : ℝ} {L : ℕ} (hL : (0:ℝ) < L) (hz : 1 ≤ z)
    (bound : log M - log L ≤ z)
    (ha : 0 < a) (small : a*z ≤ 1) (cost : (L:ℝ)*a = 8*(1+log z))
    (u : ℕ → ℝ) (low : ∀ i ≤ L, (L:ℝ) ≤ u i)
    (high : ∀ i ≤ L, 2*u i ≤ M)
    (mono : ∀ i < L, u i ≤ u (i+1))
    (fast : ∀ i < L, a * (u i * (log M - log (u i))) ≤ u (i+1)-u i ∨
            a * (u (i+1) * (log M - log (u (i+1)))) ≤ u (i+1)-u i) : False := by
  have above : ∀ i ≤ L, log M - log (u i) ≤ z := by
    intro i hi
    linarith [Real.log_le_log hL (low i hi)]
  have sum : ∀ i ≤ L, i * (a/4) + log (log M - log (u i)) ≤ log z := by
    intro i
    induction i with
    | zero =>
      intro _
      rw [Nat.cast_zero,zero_mul,zero_add]
      exact Real.log_le_log (by linarith [scale (hL.trans_le (low 0 (by omega))) (high 0 (by omega))])
        (above 0 (by omega))
    | succ i ih =>
      intro hi
      have d := drop_log (hL.trans_le (low i (by omega))) (mono i hi) (high (i+1) hi)
        (above i (by omega)) ha small (fast i hi)
      rw [Nat.cast_add_one]
      linarith [ih (by omega)]
  have h := scale (hL.trans_le (low L le_rfl)) (high L le_rfl)
  have last : -1 ≤ log (log M - log (u L)) := by
    have := Real.log_le_log (by norm_num : (0:ℝ) < 1/2) h
    rw [one_div,Real.log_inv] at this
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [sum L le_rfl,Real.log_nonneg hz]
end ReverseBall
