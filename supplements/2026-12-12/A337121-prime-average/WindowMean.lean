import ShiftMean
namespace A337121Sieve
open Finset Real

/-- Beyond a polylogarithmic cutoff, the shifted weight has bounded mean over prime arguments. -/
theorem shifted_prime_window : ∃ U : ℕ, ∃ B : ℝ, 0<B ∧ ∀ {p X : ℕ},
    U≤X → 2≤p → X≤2*p → (log (8*(p:ℝ)))^56 ≤ X →
    (∑ m ∈ X.primesLE, divisorWeight 14 (p+m))*log X ≤ B*X := by
  obtain ⟨U,hu⟩ := shifted_mean
  obtain ⟨K,kp,hk⟩ := clipped_inverse
  refine ⟨max U 2,9*exp 28+8*K^14,by positivity,?_⟩
  intro p X ux pp xp cut
  have x2 : 2≤X := by omega
  have x1 : (1:ℝ)≤X := by exact_mod_cast (show 1≤X by omega)
  have lp : 0<log X := log_pos (by exact_mod_cast (show 1<X by omega))
  let t := sqrt (sqrt X)
  have rt : 0<t := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by linarith))
  have s1 : t^2=sqrt X := Real.sq_sqrt (Real.sqrt_nonneg _)
  have s2 := Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) X)
  have r1 : 1 ≤ sqrt X := le_sqrt_of_sq_le (by simpa using x1)
  have lg : log X ≤ 4*t := by
    have e : log t=log X/2/2 := by dsimp [t];rw [Real.log_sqrt (Real.sqrt_nonneg _),Real.log_sqrt (by positivity)]
    linarith only [e,Real.log_le_sub_one_of_pos rt]
  let L := log (8*(p:ℝ))
  have le : L^14 ≤ t := le_sqrt_of_sq_le (le_sqrt_of_sq_le (by
    change ((L^14)^2)^2 ≤ _ 
    rw [←pow_mul,←pow_mul];exact cut))
  have inv : (primeProd (p+X))⁻¹ ≤ K*L := by
    have c := hk (m:=p+X) (W:=p+X) (by omega) (by omega)
    rw [min_self] at c
    apply c.trans
    apply mul_le_mul_of_nonneg_left _ kp.le
    apply Real.log_le_log (by positivity)
    push_cast;exact_mod_cast (show 2*(p+X)≤8*p by omega)
  have pinv := pow_le_pow_left₀ (inv_nonneg.mpr (prod_pos' _).le) inv 14
  rw [mul_pow] at pinv
  have pc := pinv.trans (mul_le_mul_of_nonneg_left le (pow_nonneg kp.le _))
  have err := mul_le_mul (mul_le_mul (show sqrt X+1≤2*sqrt X by linarith) pc
    (by positivity : 0≤((primeProd (p+X))⁻¹)^14) (by positivity)) lg lp.le (by positivity)
  have eq : 2*sqrt X*(K^14*t)*(4*t) = 8*K^14*X := by
    calc _ = 8*K^14*(sqrt X*t^2) := by ring
         _ = _ := by rw [s1,←sq,s2]
  have z := mul_le_mul_of_nonneg_right (hu (a:=p) (by omega : U≤X)) lp.le
  have cancel : 9*(X:ℝ)/log X*exp 28*log X=9*X*exp 28 := by field_simp [lp.ne']
  nlinarith only [z,err.trans_eq eq,cancel]

end A337121Sieve
