import FixedBand
import Exceptions
namespace QuadraticHalf
open Finset Real Filter
open scoped Topology

theorem fixed_grid : ∃ T : ℕ, ∀ t : ℕ, T≤t →
    ((exceptions (t^12289)).card:ℝ) ≤ 20*(t:ℝ)^12288 := by
  have lg : log (256:ℝ)=8*log 2 := by rw [show (256:ℝ)=2^(8:ℕ) by norm_num,Real.log_pow]; norm_num
  have bounds : log (256:ℝ) ∈ Set.Ioo 5 10 := by
    rw [Set.mem_Ioo,lg]; constructor <;> linarith [Real.log_two_gt_d9,Real.log_two_lt_d9]
  obtain ⟨T,hT⟩ := eventually_atTop.1 (fixed_band_limit.eventually (Ioo_mem_nhds bounds.1 bounds.2))
  refine ⟨max 4 T,?_⟩
  intro t ht
  have h4 : 4≤t := (le_max_left _ _).trans ht
  have band := hT t ((le_max_right _ _).trans ht)
  change 5<harmonic (primesBetween t (t^256)) ∧ harmonic (primesBetween t (t^256))<10 at band
  have big : t≤t^256 := by simpa using Nat.pow_le_pow_right (by omega : 0<t) (by decide : 1≤256)
  have bound := finite_exception_bound (t^12289) t (t^256) h4 big band.1.le
  push_cast at bound
  have p : 0<(t:ℝ) := by exact_mod_cast (show 0<t by omega)
  have main : (t:ℝ)^12289*harmonic (primesBetween t (t^256))/t =
      (t:ℝ)^12288*harmonic (primesBetween t (t^256)) := by
    rw [show (12289:ℕ)=12288+1 by decide,pow_succ];field_simp
  have sq : ((t:ℝ)^256)^2 ≤ (t:ℝ)^12288 := by
    rw [←pow_mul]; apply pow_le_pow_right₀ (by exact_mod_cast (show 1≤t by omega)); decide
  rw [main,←pow_mul,show 256*48=12288 by decide] at bound
  have hmul := mul_le_mul_of_nonneg_left band.2.le (show 0≤(t:ℝ)^12288 by positivity)
  linarith only [bound,sq,hmul]
end QuadraticHalf
