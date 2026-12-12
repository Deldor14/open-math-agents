import Band
import Mathlib.Analysis.Complex.ExponentialBounds
namespace QuadraticHalf
open Finset Real Filter
open scoped Topology
/-- In the band (t,t^256] the reciprocal prime sum tends to log 256. -/
theorem fixed_band_limit :
    Tendsto (fun t : ℕ => harmonic (primesBetween t (t^256))) atTop (𝓝 (log 256)) := by
  have E : Tendsto Mertens.E₂p atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have g : Tendsto (fun t : ℕ => (t:ℝ)^256) atTop atTop :=
    (tendsto_pow_atTop (by decide : 256≠0)).comp tendsto_natCast_atTop_atTop
  have conv := ((tendsto_const_nhds (x:=(log 256))).add (E.comp g)).sub
    (E.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  simp only [add_zero,sub_zero] at conv
  apply conv.congr'
  filter_upwards [eventually_ge_atTop (2:ℕ)] with t ht
  have pt : t≤t^256 := by simpa using Nat.pow_le_pow_right (by omega : 0<t) (by decide : 1≤256)
  have f (n : ℕ) : harmonic (primesBetween 0 n) = log (log n)+Mertens.M+Mertens.E₂p n := by
    simpa [harmonic,primesBetween] using Mertens.sum_prime_div_eq (n:ℝ)
  have form : log (log (((t^256:ℕ):ℝ))) = log 256 + log (log t) := by
    rw [Nat.cast_pow,log_pow,log_mul (by norm_num) (Real.log_pos (by exact_mod_cast (show 1<t by omega))).ne']
    norm_num
  change log 256 + Mertens.E₂p ((t:ℝ)^256) - Mertens.E₂p t = _
  rw [split_harmonic pt,f,f,form,Nat.cast_pow]
  ring
end QuadraticHalf
