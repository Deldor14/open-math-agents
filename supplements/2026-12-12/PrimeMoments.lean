import MomentTransfer

namespace A337121Moments
open Filter Finset
open scoped Topology

noncomputable def scaleX (X : ℕ) : ℝ := (X:ℝ)/Real.log X
noncomputable def scaleHits (σ : ℝ) (X : ℕ) : ℝ := σ*X/(64*(Real.log X)^3)
noncomputable def moment (r X : ℕ) : ℝ :=
  ∑ p ∈ primes X, ((witnesses X p).card:ℝ)^r

/-- The two raw pattern counts, in the normalization of Green–Tao, and
the usual prime number theorem imply a relative density-one lower bound
for the exact OEIS counting function. -/
theorem of_raw_moments (σ : ℝ) (pos : 0 < σ)
    (pnt : Tendsto (fun X => ((primes X).card:ℝ)/scaleX X) atTop (𝓝 1))
    (one : Tendsto (fun X => moment 1 X/(scaleX X*scaleHits σ X)) atTop (𝓝 1))
    (two : Tendsto (fun X => moment 2 X/(scaleX X*(scaleHits σ X)^2)) atTop (𝓝 1)) :
    Tendsto (fun X => (((primes X).filter (fun p => (reps p:ℝ) ≤ scaleHits σ X/2)).card:ℝ) /
       ((primes X).card:ℝ)) atTop (𝓝 0) := by
  have large : ∀ᶠ X : ℕ in atTop, 0 < scaleX X ∧ 0 < scaleHits σ X := by
    filter_upwards [eventually_gt_atTop 1] with X hx
    have high : (1:ℝ) < X := by exact_mod_cast hx
    have logpos := Real.log_pos high
    dsimp [scaleX,scaleHits]
    constructor <;> positivity
  have pop : ∀ᶠ X : ℕ in atTop, (primes X).Nonempty := by
    filter_upwards [large,pnt.eventually (lt_mem_nhds (show (0:ℝ)<1 by norm_num))] with X hx pr
    have cp := (div_pos_iff_of_pos_right hx.1).mp pr
    exact card_pos.mp (by exact_mod_cast cp)
  apply density_one _ (large.mono (fun _ h => h.2)) pop
  · have lim := one.div pnt (by norm_num : (1:ℝ) ≠ 0)
    rw [div_one] at lim
    apply lim.congr'
    filter_upwards [large,pop] with X hp ne
    have cp : (0:ℝ) < (primes X).card := by exact_mod_cast card_pos.mpr ne
    simp only [Pi.div_apply,avg,moment,pow_one,← sum_div]
    field_simp [hp.1.ne',hp.2.ne',cp.ne'] <;> ring
  · have lim := two.div pnt (by norm_num : (1:ℝ) ≠ 0)
    rw [div_one] at lim
    apply lim.congr'
    filter_upwards [large,pop] with X hp ne
    have cp : (0:ℝ) < (primes X).card := by exact_mod_cast card_pos.mpr ne
    simp only [Pi.div_apply,avg,moment,div_pow,← sum_div]
    field_simp [hp.1.ne',hp.2.ne',cp.ne'] <;> ring

#print axioms of_raw_moments
end A337121Moments
