import MertensLimit
namespace Primorial
open Finset Nat Filter Real SafeWindows SafeCapacity

theorem effectiveWindow (N t K e : ℕ) (win : Window t K) (budget : N.primeCounting + e ≤ t) :
    E N 0*((e:ℝ)+1) ≤ (K:ℝ) := by
  let M := (N.factorial^4)^2
  have hm : 0 < M := pow_pos (pow_pos (Nat.factorial_pos _) _) _
  have support (p : ℕ) (hp : Nat.Prime p) (dv : p ∣ M) : p ∣ 210 ∨ p ∈ N.primesLE := by
    have div : p ∣ N.factorial^4 := hp.dvd_of_dvd_pow dv
    exact Or.inr (Nat.mem_primesLE.mpr ⟨hp.dvd_factorial.mp (hp.dvd_of_dvd_pow div),hp⟩)
  have size := average win e M hm N.primesLE (fun _ hp => Nat.prime_of_mem_primesLE hp)
    (by rw [Nat.primesLE_card_eq_primeCounting]; exact budget) support
  have pos : 0 < (M.totient:ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc, mul_comm _ (K:ℝ)]
  calc
    _ ≤ (M:ℝ)*((e:ℝ)+1) := mul_le_mul_of_nonneg_right (ratio N).le (by positivity)
    _ ≤ (K:ℝ)*M.totient := by exact_mod_cast size

theorem eventualWindow {c : ℝ} (hc : c < Real.exp Real.eulerMascheroniConstant) :
    ∀ᶠ t : ℕ in atTop, ∀ K, Window t K → c*(t:ℝ)*Real.log t ≤ (K:ℝ) := by
  obtain ⟨b,cb,bg⟩ := exists_between (max_lt hc (Real.exp_pos _))
  have cp := (le_max_left _ _).trans_lt cb
  have bp := (le_max_right _ _).trans_lt cb
  have limit := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually
    (Chebyshev.eventually_primeCounting_le one_pos)
  have growth : Tendsto (fun n : ℕ => Real.log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [limit,eventual bg,eventually_ge_atTop 2,
    growth.eventually (eventually_ge_atTop (b*(Real.log 4+1)/(b-c)))] with t upper den large high
  rw [Nat.floor_natCast] at upper
  have size : t.primeCounting ≤ t := by
    rw [← Nat.primesLE_card_eq_primeCounting,Nat.primesLE_eq_filter_Icc_one]
    simpa using Finset.card_filter_le (Finset.Icc 1 t) Nat.Prime
  have lp : 0 < Real.log t := Real.log_pos (by exact_mod_cast (show 1 < t by omega))
  have top := (le_div_iff₀ lp).mp upper
  intro K win
  have lower := effectiveWindow t t K (t-t.primeCounting) win (by omega)
  rw [Nat.cast_sub size] at lower
  have nonneg : 0 ≤ (t:ℝ)-t.primeCounting+1 := by
    have le : (t.primeCounting:ℝ) ≤ t := by exact_mod_cast size
    linarith
  have step : b*Real.log t ≤ E t 0 := by
    apply le_trans _ den
    exact mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by simp)) bp.le
  have useful := (mul_le_mul_of_nonneg_right step nonneg).trans lower
  have h := (div_le_iff₀ (sub_pos.mpr cp)).mp high
  linarith only [useful,mul_pos bp lp,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg t),
    mul_le_mul_of_nonneg_left top bp.le]

end Primorial
#print axioms Primorial.eventualWindow
