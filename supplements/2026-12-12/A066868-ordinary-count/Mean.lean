import PrimeSuccess

namespace OrdinaryPrimeCounts
open Filter Finset Topology
open scoped Classical

/-- Ordinary mean of partial sums over the half-open interval [0,N). -/
def Mean (f : ℕ → ℝ) (a : ℝ) : Prop :=
  Tendsto (fun N : ℕ => (∑ n ∈ range N, f n)/(N:ℝ)) atTop (𝓝 a)

variable {f g : ℕ → ℝ} {a b : ℝ}

theorem Mean.add (hf : Mean f a) (hg : Mean g b) : Mean (fun n => f n+g n) (a+b) := by
  simpa only [Mean, sum_add_distrib, add_div] using Filter.Tendsto.add hf hg

theorem Mean.sub (hf : Mean f a) (hg : Mean g b) : Mean (fun n => f n-g n) (a-b) := by
  simpa only [Mean, sum_sub_distrib, sub_div] using Filter.Tendsto.sub hf hg

theorem Mean.scale (hf : Mean f a) (c : ℝ) : Mean (fun n => c*f n) (c*a) := by
  simpa only [Mean, ← mul_sum, mul_div_assoc] using Filter.Tendsto.const_mul c hf

theorem Mean.replace (h : Mean f a) (eq : ∀ n, f n = g n) (val : a=b) : Mean g b :=
  (funext eq) ▸ val ▸ h

theorem mean_sum {ι : Type*} (I : Finset ι) (F : ι → ℕ → ℝ) (A : ι → ℝ)
    (h : ∀ i ∈ I, Mean (F i) (A i)) : Mean (fun n => ∑ i ∈ I, F i n) (∑ i ∈ I, A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [Mean]
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

/-- A summable majorant f(n)/n gives a zero ordinary mean. -/
theorem tiny (hzero : f 0 = 0) (hf : Summable (fun n => f n/(n:ℝ))) : Mean f 0 := by
  let F (N k : ℕ) := if k < N then f k/(N:ℝ) else 0
  have lim (k : ℕ) : Tendsto (fun N => F N k) atTop (𝓝 0) := by
    apply (tendsto_const_div_atTop_nhds_zero_nat (f k)).congr'
    filter_upwards [eventually_gt_atTop k] with N h
    simp [F,h]
  have dom (N k : ℕ) : ‖F N k‖ ≤ ‖f k/(k:ℝ)‖ := by
    rcases k.eq_zero_or_pos with rfl|hk
    · simp [F,hzero]
    by_cases h : k<N
    · simp only [F,if_pos h,norm_div,Real.norm_natCast]
      exact div_le_div_of_nonneg_left (norm_nonneg _) (by exact_mod_cast hk) (by exact_mod_cast h.le)
    simpa only [F,if_neg h,norm_zero] using norm_nonneg (f k/(k:ℝ))
  have ht := tendsto_tsum_of_dominated_convergence (f:=F) (g:=fun _ => (0:ℝ))
    hf.norm lim (Eventually.of_forall dom)
  simp only [tsum_zero] at ht
  apply ht.congr'
  filter_upwards with N
  rw [tsum_eq_sum (s:=range N) (fun k hk => by simp [F, Finset.mem_range.not.mp hk]),
    Finset.sum_div]
  exact sum_congr rfl fun k hk => by simp [F,mem_range.mp hk]

theorem finite_part (f : ℕ → ℝ) (T : ℕ) : Mean (fun n => if n ≤ T then f n else 0) 0 := by
  let S := ∑ n ∈ range (T+1), f n
  apply (tendsto_const_div_atTop_nhds_zero_nat S).congr'
  filter_upwards [eventually_ge_atTop (T+1)] with N hN
  congr 1
  dsimp [S]
  rw [← sum_filter]
  congr 1
  ext i
  simp only [mem_filter, mem_range]
  omega

theorem below (pos : ∀ n, 0 ≤ f n)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ g : ℕ → ℝ, ∃ c : ℝ,
      Mean g c ∧ c < ε ∧ ∀ n, f n ≤ g n) : Mean f 0 := by
  rw [Mean, tendsto_order]
  constructor
  · intro l hl
    exact Eventually.of_forall fun N => hl.trans_le (div_nonneg (sum_nonneg fun n _ => pos n) (Nat.cast_nonneg N))
  · intro u hu
    obtain ⟨g,c,h,hc,hle⟩ := approx u hu
    filter_upwards [h.eventually_lt_const hc] with N hN
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right (sum_le_sum fun n _ => hle n) (Nat.cast_nonneg N)) hN

end OrdinaryPrimeCounts
