import Crescita
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter Topology
open OMA.S_oeis_a249565
namespace TruncatedSquare

noncomputable def logCount (n : ℕ) := Real.log (a n : ℝ)
theorem realPos (n : ℕ) : 0 < (a n : ℝ) := by exact_mod_cast positive n

theorem sublog : Subadditive logCount := by
  intro m n
  have H : (a (m+n) : ℝ) ≤ (a m : ℝ)*(a n : ℝ) := by exact_mod_cast submul m n
  simpa only [logCount,Real.log_mul (realPos m).ne' (realPos n).ne'] using
    Real.log_le_log (realPos _) H

theorem boundedLog : BddBelow (Set.range fun n : ℕ => logCount n/n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨n,rfl⟩
  have h : (1:ℝ) ≤ a n := by exact_mod_cast positive n
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

noncomputable def rate : ℝ := sublog.lim
noncomputable def mu : ℝ := Real.exp rate

theorem growthRate : Tendsto (fun n : ℕ => logCount n/n) atTop (𝓝 rate) :=
  sublog.tendsto_lim boundedLog

theorem rootLimit : Tendsto (fun n : ℕ => Real.rpow (a n : ℝ) (1/(n:ℝ))) atTop (𝓝 mu) := by
  unfold mu
  convert (Real.continuous_exp.tendsto rate).comp growthRate using 1
  funext n
  change (a n : ℝ) ^ (1/(n:ℝ)) = Real.exp (logCount n/n)
  rw [Real.rpow_def_of_pos (realPos n)]
  simp [logCount,div_eq_mul_inv]

noncomputable def centered (n : ℕ) : ℝ :=
  logCount n - n*rate - (11/32:ℝ)*Real.log n

theorem centeredRate : Tendsto (fun n : ℕ => centered n/n) atTop (𝓝 0) := by
  have ln : Tendsto (fun n : ℕ => Real.log n/n) atTop (𝓝 0) := by
    have H := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).tendsto_div_nhds_zero
    simpa [Function.comp_def] using H.comp tendsto_natCast_atTop_atTop
  have H := (growthRate.sub (tendsto_const_nhds (x := rate))).sub (ln.const_mul (11/32:ℝ))
  have L : rate-rate-(11/32:ℝ)*0 = 0 := by ring
  rw [L] at H
  refine H.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  unfold centered
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

theorem centeredDyadic (n : ℕ) (hn : 0<n) :
    Tendsto (fun j : ℕ => centered (2^j*n)/(2:ℝ)^j) atTop (𝓝 0) := by
  have grows : Tendsto (fun j : ℕ => 2^j*n) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_right (2^j) hn)
      (tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ)<2))
  have H := (centeredRate.comp grows).mul_const (n:ℝ)
  rw [zero_mul] at H
  refine H.congr (fun j => ?_)
  change centered (2^j*n)/(↑(2^j*n):ℝ)*n = centered (2^j*n)/(2:ℝ)^j
  push_cast
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

noncomputable def normalized (n : ℕ) : ℝ :=
  (a n : ℝ) / (mu^n * Real.rpow (n:ℝ) (11/32))

theorem normalizedEq {n : ℕ} (hn : 0<n) : normalized n = Real.exp (centered n) := by
  have hn' : 0<(n:ℝ) := by exact_mod_cast hn
  change (a n : ℝ)/(mu^n * (n:ℝ)^(11/32:ℝ)) = Real.exp (centered n)
  rw [centered,Real.exp_sub,Real.exp_sub,logCount,Real.exp_log (realPos n),
    Real.exp_nat_mul,Real.rpow_def_of_pos hn']
  unfold mu
  rw [mul_comm (11/32:ℝ), div_div]

end TruncatedSquare
