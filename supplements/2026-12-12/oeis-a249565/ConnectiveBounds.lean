import SquareGrowth
namespace TruncatedSquare.SquareBounds
open TruncatedSquare OMA.S_oeis_a249565 Filter Topology

theorem finiteUpper (r : ℝ) (hr : 1 ≤ r) (h : entry r true ≤ r^4) (n : ℕ) :
    (a (n+1) : ℝ) ≤ (45*r^3)*r^n := by
  have B (d : Dir) (s : Mask) (hd : d ∈ s) : (model true n d s : ℝ) ≤ (15*r^3)*r^n :=
    (upperModel r hr h n d s hd).trans
      (mul_le_mul_of_nonneg_right (weightBound r hr true d s) (pow_nonneg (zero_le_one.trans hr) _))
  have A : (a (n+1) : ℝ) ≤ (model true n 1 {0,1} : ℝ) + model true n 3 {0,3} + model true n 2 {2} :=
    by exact_mod_cast firstUpper n
  linarith [B 1 {0,1} (by decide),B 3 {0,3} (by decide),B 2 {2} (by decide)]

theorem finiteLower (r : ℝ) (hr : 1 ≤ r) (h : r^4 ≤ entry r false) (n : ℕ) :
    r^n ≤ (a n : ℝ)*(15*r^3) := by
  have L := lowerModel r hr h n 2 {2} (by decide)
  rw [entryWeight r false 2 (Or.inr (by decide))] at L
  have w : 1 ≤ entry r false := (one_le_pow₀ hr).trans h
  have A : (model false n 2 {2} : ℝ) ≤ a n := by exact_mod_cast firstLower n
  exact (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans hr) _) w).trans <|
    L.trans <| mul_le_mul_of_nonneg_right A (by positivity)

/-- If two positive sequences satisfy f ≤ C*g, their limiting logarithmic rates
have the same order. No rate of convergence is assumed. -/
private theorem compareRate {f g : ℕ → ℝ} {a b C : ℝ} (hc : 0<C)
    (hf : ∀ n, 0<f n) (hg : ∀ n, 0<g n) (H : ∀ n, f n ≤ C*g n)
    (F : Tendsto (fun n : ℕ => Real.log (f n)/n) atTop (𝓝 a))
    (G : Tendsto (fun n : ℕ => Real.log (g n)/n) atTop (𝓝 b)) : a ≤ b := by
  have Z : Tendsto (fun n : ℕ => Real.log C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have T := Z.add G
  rw [zero_add] at T
  apply le_of_tendsto_of_tendsto' F T
  intro n
  have q := Real.log_le_log (hf n) (H n)
  rw [Real.log_mul hc.ne' (hg n).ne'] at q
  exact (div_le_div_of_nonneg_right q (Nat.cast_nonneg n)).trans_eq (add_div _ _ _)

private theorem powerRate {r : ℝ} (_hr : 0<r) :
    Tendsto (fun n : ℕ => Real.log (r^n)/n) atTop (𝓝 (Real.log r)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ne_atTop 0] with n hn
  rw [Real.log_pow]
  field_simp [show (n:ℝ) ≠ 0 by exact_mod_cast hn]

theorem upperRate (r : ℝ) (hr : 1 ≤ r) (h : 2*r^2+2*r+2 ≤ r^4) : mu ≤ r := by
  have pos := zero_lt_one.trans_le hr
  have B (n : ℕ) : (a n : ℝ) ≤ (45*r^3)*r^n := by
    cases n with
    | zero =>
      rw [show a 0 = 1 from rfl, Nat.cast_one]
      rw [pow_zero,mul_one]
      linarith [one_le_pow₀ (n:=3) hr]
    | succ k =>
      apply (finiteUpper r hr h k).trans
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (pow_nonneg pos.le _) hr) (by positivity)
  have L := compareRate (C:=45*r^3) (by positivity) realPos (fun n => pow_pos pos n)
    B growthRate (powerRate pos)
  simpa only [mu,Real.exp_log pos] using Real.exp_le_exp.mpr L

theorem lowerRate (r : ℝ) (hr : 1 ≤ r) (h : r^4 ≤ r^2+2*r+1) : r ≤ mu := by
  have pos := zero_lt_one.trans_le hr
  have B (n : ℕ) : r^n ≤ (15*r^3)*(a n : ℝ) := by
    simpa only [mul_comm (15*r^3)] using finiteLower r hr h n
  have L := compareRate (C:=15*r^3) (by positivity) (fun n => pow_pos pos n) realPos
    B (powerRate pos) growthRate
  simpa only [mu,Real.exp_log pos] using Real.exp_le_exp.mpr L

theorem goldenLower : (1+Real.sqrt 5)/2 ≤ mu := by
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have nn := Real.sqrt_nonneg (5:ℝ)
  apply lowerRate
  · nlinarith
  · have eq : ((1+Real.sqrt 5)/2)^2 = (1+Real.sqrt 5)/2+1 := by nlinarith
    apply le_of_eq
    calc
      _ = (((1+Real.sqrt 5)/2)^2)^2 := by ring
      _ = ((1+Real.sqrt 5)/2+1)^2 := congrArg (fun t : ℝ => t^2) eq
      _ = _ := by ring

theorem rationalUpper : mu ≤ 189933/100000 := by apply upperRate <;> norm_num

end TruncatedSquare.SquareBounds
