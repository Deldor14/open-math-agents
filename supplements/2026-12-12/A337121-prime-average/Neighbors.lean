import WeightMean

namespace A337121Sieve
open Finset Real

theorem divisor_weight_pos {C : ℝ} (hc : 0 ≤ C) (n : ℕ) : 0 < divisorWeight C n := by
  apply prod_pos
  intro q hq
  have := div_nonneg hc (Nat.cast_nonneg (α:=ℝ) q)
  linarith

theorem prime_weight_bound {p : ℕ} (h : p.Prime) : divisorWeight 14 p ≤ 8 := by
  simp only [divisorWeight,h.primeFactors,prod_singleton]
  have h2 : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  have r : 14/(p:ℝ) ≤ 7 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  linarith

theorem cube_weight (n : ℕ) : divisorWeight 14 n ^ 3 ≤ divisorWeight 1024 n := by
  unfold divisorWeight; rw [←prod_pow]
  apply prod_le_prod
  · intro q hq; positivity
  intro q hq
  have h2 : (2:ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).two_le
  let t := 1/(q:ℝ)
  have nn : 0 ≤ t := by dsimp [t]; positivity
  have up : t ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) h2
  have sq : t^2 ≤ t/2 := by nlinarith only [mul_nonneg nn (sub_nonneg.mpr up)]
  have cu : t^3 ≤ t^2/2 := by nlinarith only [mul_nonneg (sq_nonneg t) (sub_nonneg.mpr up)]
  have a : 14/(q:ℝ)=14*t := by dsimp [t];ring
  have b : 1024/(q:ℝ)=1024*t := by dsimp [t];ring
  rw [a,b]
  nlinarith only [sq,cu,nn]

private theorem triple (x y z : ℕ) :
    divisorWeight 14 x*divisorWeight 14 y*divisorWeight 14 z ≤
    divisorWeight 1024 x + divisorWeight 1024 y + divisorWeight 1024 z := by
  let w := divisorWeight 14
  let M := max (w x) (max (w y) (w z))
  have a : w x ≤ M := le_max_left .. 
  have b : w y ≤ M := (le_max_left ..).trans (le_max_right ..)
  have c : w z ≤ M := (le_max_right ..).trans (le_max_right ..)
  have comp : w x*w y*w z ≤ M^3 := by
    rw [pow_succ,pow_two]
    have nn (t) : 0≤w t := (divisor_weight_pos (by norm_num) t).le
    exact mul_le_mul (mul_le_mul a b (nn _) ((nn _).trans a)) c (nn _) (mul_nonneg ((nn _).trans a) ((nn _).trans a))
  have non (n) := (divisor_weight_pos (by norm_num : (0:ℝ)≤1024) n).le
  apply comp.trans
  rcases le_total (w x) (max (w y) (w z)) with h|h
  · dsimp [M];rw [max_eq_right h]
    rcases le_total (w y) (w z) with h'|h'
    · rw [max_eq_right h'];linarith [cube_weight z,non x,non y]
    · rw [max_eq_left h'];linarith [cube_weight y,non x,non z]
  · dsimp [M];rw [max_eq_left h];linarith [cube_weight x,non y,non z]

theorem large_penalty {p k : ℕ} (pr : p.Prime) (hk : 2 ≤ k) :
    penalty (30*p*k*(k+1)*(k-1)) ≤ 8*divisorWeight 14 30*
      (divisorWeight 1024 (k-1)+divisorWeight 1024 k+divisorWeight 1024 (k+1)) := by
  have h30 := weight_mul (C:=14) (by norm_num) (by decide : 0<30) pr.pos
  have hp := prime_weight_bound pr
  have pk : 0<k := by omega
  have p' := pr.pos
  have km : 0<k-1 := by omega
  have nn (n) := (divisor_weight_pos (by norm_num : (0:ℝ)≤14) n).le
  calc _ ≤ divisorWeight 14 (30*p*k*(k+1)*(k-1)) := penalty_le_weight _
       _ ≤ _ := weight_mul (by norm_num) (by positivity) km
       _ ≤ ((divisorWeight 14 (30*p*k)*divisorWeight 14 (k+1))*divisorWeight 14 (k-1)) := by
         exact mul_le_mul_of_nonneg_right (weight_mul (by norm_num) (by positivity) (by positivity)) (nn _)
       _ ≤ (((divisorWeight 14 (30*p)*divisorWeight 14 k)*divisorWeight 14 (k+1))*divisorWeight 14 (k-1)) := by
         exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (weight_mul (by norm_num) (by positivity) pk) (nn _)) (nn _)
       _ ≤ (((divisorWeight 14 30*8)*divisorWeight 14 k)*divisorWeight 14 (k+1))*divisorWeight 14 (k-1) := by
         exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h30.trans (mul_le_mul_of_nonneg_left hp (nn _))) (nn _)) (nn _)) (nn _)
       _ = (8*divisorWeight 14 30)*(divisorWeight 14 (k-1)*divisorWeight 14 k*divisorWeight 14 (k+1)) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (triple ..) (mul_nonneg (by norm_num) (nn _))

end A337121Sieve
