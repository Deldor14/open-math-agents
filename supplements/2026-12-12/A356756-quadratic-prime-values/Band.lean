import PrimeProduct
namespace QuadraticHalf
open Finset Real
def primesBetween (a b : ℕ) := (Ioc a b).filter Nat.Prime
noncomputable def harmonic (T : Finset ℕ) : ℝ := ∑ q ∈ T, (1:ℝ)/q

lemma split_harmonic {a b : ℕ} (h : a≤b) :
    harmonic (primesBetween a b) = harmonic (primesBetween 0 b)-harmonic (primesBetween 0 a) := by
  have E : primesBetween 0 b = primesBetween 0 a ∪ primesBetween a b := by
    ext x; by_cases hp : Nat.Prime x <;> simp [primesBetween,hp] <;> omega
  have dis : Disjoint (primesBetween 0 a) (primesBetween a b) := by
    rw [disjoint_left]; intro q hl hr
    exact (not_lt_of_ge (mem_Ioc.mp (mem_filter.mp hl).1).2) (mem_Ioc.mp (mem_filter.mp hr).1).1
  unfold harmonic; rw [E,sum_union dis]; ring

/-- A fixed power band contains a uniformly positive amount of prime reciprocal mass. -/
theorem power_band : ∃ K : ℕ, 1≤K ∧ ∃ D : ℝ, 0<D ∧ ∀ t : ℕ, 2≤t →
    5 ≤ harmonic (primesBetween t (t^K)) ∧ harmonic (primesBetween t (t^K)) ≤ D := by
  obtain ⟨C,hC⟩ := Mertens.sum_prime_div_eq_log_log
  have h (t : ℕ) (ht : 2≤t) : |harmonic (primesBetween 0 t)-log (log t)|≤C := by
    simpa [harmonic,primesBetween] using hC (t:ℝ) (by exact_mod_cast ht)
  obtain ⟨K,hK⟩ := exists_nat_gt (Real.exp (5+2*|C|))
  have pos : 0<(K:ℝ) := (Real.exp_pos _).trans hK
  have kn : 1≤K := by exact_mod_cast (show 0<(K:ℝ) from pos)
  have lg : 5+2*|C| < log K := (Real.lt_log_iff_exp_lt pos).mpr hK
  refine ⟨K,kn, log K+2*|C|+1,by linarith [abs_nonneg C],?_⟩
  intro t ht
  have tt : t ≤ t^K := by simpa using Nat.pow_le_pow_right (by omega : 0<t) kn
  have h₁ := abs_le.mp (h t ht)
  have h₂ := abs_le.mp (h (t^K) (ht.trans tt))
  have lt : 0<log (t:ℝ) := Real.log_pos (by exact_mod_cast (show 1<t by omega))
  have formula : log (log ((t^K:ℕ):ℝ)) = log K+log (log t) := by
    rw [Nat.cast_pow,Real.log_pow,Real.log_mul pos.ne' lt.ne']
  rw [formula] at h₂
  rw [split_harmonic tt]
  constructor <;> linarith [le_abs_self C]
end QuadraticHalf
