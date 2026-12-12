import Aggregate
import Choice
namespace A337121Sieve
open Finset Real A337121Upper OMA.S_oeis_a337121

private theorem scale_log : ∃ B : ℝ, 0 < B ∧ ∀ {W Y : ℕ}, 2 ≤ W → 2 ≤ Y →
    scale W Y*(log W)^3 ≤ B*(log Y)^3 := by
  obtain ⟨c,C,cp,Cp,est⟩ := product_estimate
  let B := exp (6/log 2)*C^3*(c⁻¹)^3
  refine ⟨B,by dsimp [B]; positivity,?_⟩
  intro W Y w y
  have lw := (est W w).2
  have ly := (est Y y).1
  have iy : (primeProd Y)⁻¹ ≤ c⁻¹*log Y := by
    rw [inv_le_iff_one_le_mul₀ (prod_pos' _)]
    calc 1 = c⁻¹*c := (inv_mul_cancel₀ cp.ne').symm
         _ ≤ c⁻¹*(primeProd Y*log Y) := mul_le_mul_of_nonneg_left ly (inv_nonneg.mpr cp.le)
         _ = _ := by ring
  have logw : 0 ≤ log W := log_nonneg (by exact_mod_cast (show 1 ≤ W by omega))
  calc _ = exp (6/log 2)*(primeProd W*log W)^3*((primeProd Y)⁻¹)^3 := by unfold scale;ring
       _ ≤ exp (6/log 2)*C^3*(c⁻¹*log Y)^3 := by
            have pos := inv_nonneg.mpr (prod_pos' Y).le
            exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg (prod_pos' W).le logw) lw 3) (exp_nonneg _))
              (pow_le_pow_left₀ pos iy 3) (pow_nonneg pos _) (by positivity)
       _ = _ := by dsimp [B];ring

/-- Uniform in the integer parameter, including all primes above the stated threshold. -/
theorem pointwise_two_logs : ∃ A : ℝ, 0 < A ∧ ∀ p : ℕ, 2^256 ≤ p →
    ((pairs p).card:ℝ)*(log p)^2 ≤ A*(p:ℝ)*(1+log (log p))^3 := by
  obtain ⟨K,Kp,clip⟩ := clipped_inverse
  obtain ⟨B,Bp,bl⟩ := scale_log
  let D := 512^3*B*16^3
  let A := 3*(20*K+4)*D+2^160
  have dp : 0 < D := by dsimp [D];positivity
  refine ⟨A,by dsimp [A];positivity,?_⟩
  intro p big
  obtain ⟨W,H,Y,w,wh,hp,ph,y,cut,logw,logy,lp,err⟩ := dyadic_choice big
  let L := 1+log (log p)
  have Lp : 1 ≤ L := by dsimp [L]; linarith [Real.log_nonneg lp]
  have logWpos : 0 < log W := log_pos (by exact_mod_cast w)
  have logYpos : 0 < log Y := log_pos (by exact_mod_cast (show 1 < Y by omega))
  have sp : 0 ≤ scale W Y := by unfold scale;have := prod_pos' W;have := prod_pos' Y; positivity
  have lg : scale W Y*(log p)^3 ≤ D*L^3 := by
    calc _ ≤ scale W Y*(512*log W)^3 := by gcongr <;> linarith
         _ = 512^3*(scale W Y*(log W)^3) := by ring
         _ ≤ 512^3*(B*(log Y)^3) := mul_le_mul_of_nonneg_left (bl w y) (by positivity)
         _ ≤ 512^3*(B*(16*L)^3) := by gcongr
         _ = _ := by dsimp [D];ring
  have Hpos : 0 < H := by omega
  have lh := Real.log_le_log (show (0:ℝ) < H by exact_mod_cast Hpos) (Nat.cast_le.mpr hp)
  have lp3 : 1+log (2*(H:ℝ)) ≤ 3*log p := by
    rw [Real.log_mul (by norm_num) (by exact_mod_cast Hpos.ne')]
    linarith [Real.log_two_lt_d9]
  have cap := weighted_total ph hp w wh y cut Kp clip
  let F := (20*K+4)*(p:ℝ)
  have fp : 0 ≤ F := by dsimp [F];positivity
  have lead : scale W Y*(F*(1+log (2*(H:ℝ))))*(log p)^2 ≤ 3*F*(D*L^3) := by
    calc _ ≤ scale W Y*(F*(3*log p))*(log p)^2 := by gcongr
         _ = 3*F*(scale W Y*(log p)^3) := by ring
         _ ≤ _ := by gcongr
  change _ ≤ scale W Y*(F*(1+log (2*(H:ℝ))))+_ at cap
  have total := mul_le_mul_of_nonneg_right cap (sq_nonneg (log p))
  rw [add_mul] at total
  change ((2*H+2:ℕ):ℝ)*errorTerm W*(log p)^2 ≤ _ at err
  have extra := one_le_pow₀ (n:=3) Lp
  have ex := mul_le_mul_of_nonneg_left extra (show 0 ≤ (2:ℝ)^160*p by positivity)
  change _ ≤ A*(p:ℝ)*L^3
  apply total.trans
  calc _ ≤ 3*F*(D*L^3)+(2:ℝ)^160*p := add_le_add lead err
       _ ≤ 3*F*(D*L^3)+(2:ℝ)^160*p*L^3 := add_le_add_right (by simpa using ex) _
       _ = _ := by dsimp [F,A];ring

theorem oeis_two_logs : ∃ A : ℝ, 0 < A ∧ ∀ n : ℕ, 2^256 ≤ pr n →
    (a n:ℝ)*(log (pr n))^2 ≤ A*(pr n:ℝ)*(1+log (log (pr n)))^3 := by
  obtain ⟨A,ap,est⟩ := pointwise_two_logs
  exact ⟨A,ap,fun n h => by rw [A337121Upper.original];exact est _ h⟩

end A337121Sieve
#print axioms A337121Sieve.oeis_two_logs
