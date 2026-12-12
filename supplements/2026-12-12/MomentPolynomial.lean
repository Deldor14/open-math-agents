import PrimeVariance

namespace SafeMoments
open SafeDensity Real Filter Topology Polynomial

noncomputable def point (u : ℝ) (n : ℕ) := (n:ℝ)^(-u)
noncomputable def wt (f : ℕ → ℝ) (u : ℝ) (n : ℕ) := u*(f n/(n:ℝ)^(1+u))
noncomputable def test (f : ℕ → ℝ) (P : ℝ → ℝ) (u : ℝ) :=
  ∑' n : ℕ, P (point u n) * wt f u n

variable {f : ℕ → ℝ} {a : ℝ}

theorem point_mem {u : ℝ} (up : 0 < u) (n : ℕ) : point u n ∈ Set.Icc (0:ℝ) 1 := by
  unfold point
  refine ⟨by positivity,?_⟩
  rcases n.eq_zero_or_pos with rfl|hn
  · rw [Nat.cast_zero,Real.zero_rpow (by linarith)]
    norm_num
  exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hn) (by linarith)

theorem wt_nonneg (pos : ∀ n, 0 ≤ f n) {u : ℝ} (up : 0 < u) (n : ℕ) :
    0 ≤ wt f u n := mul_nonneg up.le (div_nonneg (pos n) (by positivity))

theorem wt_sum (h : Residue f a) {u : ℝ} (up : 0 < u) :
    Summable (wt f u) := (h.summable (by linarith : 1 < 1 + u)).mul_left u

theorem monomial_weight (c : ℝ) (k n : ℕ) {u : ℝ} (up : 0 < u) :
    (c * point u n ^ k) * wt f u n =
     (c/((k:ℝ)+1)) * wt f (((k:ℝ)+1)*u) n := by
  unfold point wt
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [Real.zero_rpow (by positivity : 1+u ≠ 0),
      Real.zero_rpow (by positivity : 1+((k:ℝ)+1)*u ≠ 0)]
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← Real.rpow_mul_natCast np.le,neg_mul,Real.rpow_neg np.le,
    show 1+((k:ℝ)+1)*u=1+u+u*k by ring,Real.rpow_add np (1+u) (u*k)]
  field_simp <;> ring

theorem weight_limit (h : Residue f a) (b : ℝ) (bp : 0 < b) :
    Tendsto (fun u => ∑' n, wt f (b*u) n) (𝓝[>] (0:ℝ)) (𝓝 a) := by
  have t : Tendsto (fun u : ℝ => 1 + b*u) (𝓝[>] (0:ℝ)) (𝓝[>] (1:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have co : Continuous (fun u : ℝ => 1+b*u) := by fun_prop
      simpa using co.continuousWithinAt (x:=(0:ℝ)) (s:=Set.Ioi 0) |>.tendsto
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact show 1 < 1+b*x by simpa using mul_pos bp (show 0 < x from hx)
  apply (h.limit.comp t).congr'
  filter_upwards with u
  simp only [Function.comp_apply,wt,tsum_mul_left,avg,add_sub_cancel_left]

structure TestLimit (f : ℕ → ℝ) (a : ℝ) (P : ℝ → ℝ) : Prop where
  sm : ∀ {u : ℝ}, 0 < u → Summable (fun n => P (point u n)*wt f u n)
  lim : Tendsto (test f P) (𝓝[>] (0:ℝ)) (𝓝 (a * ∫ x in (0:ℝ)..1, P x))

theorem polynomial (h : Residue f a) (P : ℝ[X]) :
    TestLimit f a (fun x => P.eval x) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq =>
    constructor
    · intro u up
      simp only [eval_add,add_mul]
      exact (hp.sm up).add (hq.sm up)
    have lim := hp.lim.add hq.lim
    simp only [eval_add,intervalIntegral.integral_add (P.continuous.intervalIntegrable _ _)
      (Q.continuous.intervalIntegrable _ _),mul_add]
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have up : 0 < u := hu
    simp only [test,add_mul,(hp.sm up).tsum_add (hq.sm up)]
  | monomial k c =>
    constructor
    · intro u up
      simp only [eval_monomial,monomial_weight c k _ up]
      exact (wt_sum h (by positivity : 0 < ((k:ℝ)+1)*u)).mul_left _
    have lim := (weight_limit h ((k:ℝ)+1) (by positivity)).const_mul (c/((k:ℝ)+1))
    simp only [eval_monomial,intervalIntegral.integral_const_mul,integral_pow,
      one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero]
    rw [show a * (c * (1 / ((k:ℝ)+1))) = (c/((k:ℝ)+1))*a by ring]
    apply lim.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [test,monomial_weight c k _ (show 0 < u from hu),tsum_mul_left]

end SafeMoments
#print axioms SafeMoments.polynomial
