import MertensMain
namespace Primorial
open Finset Nat Filter Real Topology

theorem eventual {c : ℝ} (hc : c < Real.exp eulerMascheroniConstant) :
    ∀ᶠ N : ℕ in atTop, c*Real.log (↑(N+1:ℕ):ℝ) ≤ E N 0 := by
  let G := Real.exp eulerMascheroniConstant
  have lim : Tendsto (fun k : ℕ => (k:ℝ)/((k:ℝ)+1)) atTop (𝓝 1) := by
    have d : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := by
      simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R:=ℝ)).comp (tendsto_add_atTop_nat 1)
    have l := (tendsto_const_nhds (x:=(1:ℝ))).sub d.inv_tendsto_atTop
    rw [sub_zero] at l
    apply l.congr'
    filter_upwards with n
    change 1-((n:ℝ)+1)⁻¹ = (n:ℝ)/((n:ℝ)+1)
    field_simp
    ring
  have l : Tendsto (fun k : ℕ => G*((k:ℝ)/(k+1))^2) atTop (𝓝 G) := by
    simpa using (lim.pow 2).const_mul G
  obtain ⟨k,high,hk⟩ := ((l.eventually (lt_mem_nhds hc)).and (eventually_gt_atTop 0)).exists
  have growth : Tendsto (fun N : ℕ => Real.log (↑(N+1:ℕ):ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have small : Tendsto (fun N : ℕ => -(k:ℝ)*loss/Real.log (↑(N+1:ℕ):ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop growth
  have fin := small.rexp.const_mul (G*((k:ℝ)/(k+1))^2)
  rw [Real.exp_zero,mul_one] at fin
  filter_upwards [fin.eventually (lt_mem_nhds high),eventually_gt_atTop 0] with N high hn
  exact (mul_le_mul_of_nonneg_right high.le
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ N+1 by omega)))).trans (quantitative N k hn hk)

theorem ratio (N : ℕ) :
    (↑((N.factorial^4)^2).totient:ℝ)*E N 0 = (↑((N.factorial^4)^2:ℕ):ℝ) := by
  let M := (N.factorial^4)^2
  have pm : 0 < M := pow_pos (pow_pos (factorial_pos N) _) _
  have eq : M.primeFactors=N.primesLE := by
    ext p
    rw [Nat.mem_primeFactors_of_ne_zero pm.ne',Nat.mem_primesLE]
    constructor
    · rintro ⟨pr,d⟩
      have div : p ∣ N.factorial^4 := pr.dvd_of_dvd_pow d
      exact ⟨pr.dvd_factorial.mp (pr.dvd_of_dvd_pow div),pr⟩
    rintro ⟨le,pr⟩
    exact ⟨pr,((Nat.dvd_factorial pr.pos le).trans
      (dvd_pow_self _ (by decide : 4 ≠ 0))).trans (dvd_pow_self _ (by decide : 2 ≠ 0))⟩
  have q := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors M)
  simp only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_inv,
    Rat.cast_one,eq] at q
  change (M.totient:ℝ)*E N 0=(M:ℝ)
  rw [q,E,mul_assoc,←prod_mul_distrib]
  suffices (∏ p ∈ N.primesLE, (1-(p:ℝ)⁻¹)*factor p 0) = 1 by rw [this,mul_one]
  apply prod_eq_one
  intro p hp
  have h := base_pos (Nat.prime_of_mem_primesLE hp) (le_refl (0:ℝ))
  simp only [add_zero,Real.rpow_one] at h
  simp only [factor,add_zero,Real.rpow_one,mul_inv_cancel₀ h.ne']

theorem effective {c : ℝ} (hc : c < Real.exp eulerMascheroniConstant) :
    ∀ᶠ N : ℕ in atTop,
      (↑((N.factorial^4)^2).totient:ℝ)*(c*Real.log (↑(N+1:ℕ):ℝ)) ≤
        (↑((N.factorial^4)^2:ℕ):ℝ) := by
  filter_upwards [eventual hc] with N h
  exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)).trans_eq (ratio N)

end Primorial
#print axioms Primorial.effective
