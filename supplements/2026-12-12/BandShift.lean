import BandRecip

namespace SafeMoments
open SafeDensity Real Filter Topology MeasureTheory Finset

noncomputable def prefixSum (g : ℕ → ℝ) (T : ℕ) :=
  ∑ n ∈ range (T+1), g n / (n:ℝ)

noncomputable def windowSum (g : ℕ → ℝ) (b : ℝ) (T : ℕ) :=
  ∑ n ∈ Icc 1 T with (T:ℝ)^b < (Nat.cast n:ℝ), g n / (n:ℝ)

variable {g : ℕ → ℝ} {a b : ℝ}

theorem shift_prefix (pos : ∀ n, 0 ≤ g n) (le : ∀ n, g n ≤ 1) (c : ℕ) (zero : g c = 0) :
    ∃ r : ℝ, Tendsto (fun T => prefixSum (fun n => g (c+n)) T - prefixSum g T)
      atTop (𝓝 r) := by
  let G (n : ℕ) := g n / (n:ℝ)
  let F (n : ℕ) := g (c+n)/(n:ℝ) - G (c+n)
  let R (T : ℕ) := ∑ n ∈ range (T+1), F n
  let inv (n : ℕ) := (n:ℝ)⁻¹
  have invOne (n : ℕ) : inv n ≤ 1 := by
    by_cases hz : n=0
    · simp [inv,hz]
    exact inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ n by omega))
  have cmp (n : ℕ) : 0 ≤ F n ∧ F n ≤ inv n-inv (c+n)+(if n=0 then (1:ℝ) else 0) := by
    by_cases zn : n=0
    · simp [F,zn,G,zero,inv]
      linarith [invOne c]
    have diff : 0 ≤ inv n-inv (c+n) := sub_nonneg.mpr (by
      unfold inv
      rw [← one_div,← one_div]
      exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show n ≤ c+n by omega)))
    simp only [F,G,inv,div_eq_mul_inv,← mul_sub,if_neg zn,add_zero]
    exact ⟨mul_nonneg (pos _) diff,mul_le_of_le_one_left diff (le _)⟩
  have mono : Monotone R := by
    intro T U h
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      (fun i _ _ => (cmp i).1)
  have bd : BddAbove (Set.range R) := by
    refine ⟨(c:ℝ)+1,?_⟩
    rintro _ ⟨T,rfl⟩
    apply le_trans (sum_le_sum fun n _ => (cmp n).2)
    have s := sum_range_add inv c (T+1)
    have p : ∑ i ∈ range (T+1), inv i ≤ ∑ i ∈ range (c+(T+1)), inv i :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => by unfold inv;positivity)
    have b : ∑ i ∈ range c, inv i ≤ c :=
      le_trans (sum_le_sum (fun i _ => invOne i)) (by simp)
    rw [sum_add_distrib,sum_sub_distrib]
    simp only [sum_ite_eq',mem_range,Nat.zero_lt_succ,if_true]
    linarith
  have tail : Tendsto (fun T : ℕ => ∑ i ∈ range c, G (T+1+i)) atTop (𝓝 0) := by
    have ind (i : ℕ) : Tendsto (fun T : ℕ => G (T+1+i)) atTop (𝓝 0) := by
      have grow : Tendsto (fun T : ℕ => (↑(T+1+i:ℕ):ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_atTop_mono (f:=id) (by intro n; simp; omega) tendsto_id)
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_const_nhds.div_atTop (a:=(1:ℝ)) grow)
      · exact fun n => div_nonneg (pos _) (by positivity)
      exact fun n => div_le_div_of_nonneg_right (le _) (by positivity)
    simpa using tendsto_finsetSum (range c) (fun i _ => ind i)
  have t := ((tendsto_atTop_ciSup mono bd).add tail).sub_const (∑ i ∈ range c, G i)
  refine ⟨_,t.congr' ?_⟩
  filter_upwards with T
  have eq := sum_range_add G c (T+1)
  rw [add_comm c (T+1),sum_range_add G (T+1)] at eq
  unfold R prefixSum
  rw [show (∑ n ∈ range (T+1), F n) =
    (∑ n ∈ range (T+1), g (c+n)/(n:ℝ)) - ∑ n ∈ range (T+1), G (c+n) by
      unfold F;rw [sum_sub_distrib]]
  unfold G at eq ⊢
  linarith

theorem window_eq (g : ℕ → ℝ) {T : ℕ} (ht : 1 < T) (b1 : b ≤ 1) :
    windowSum g b T = prefixSum g T - prefixSum g ⌊(T:ℝ)^b⌋₊ := by
  have tp : 1 < (T:ℝ) := by exact_mod_cast ht
  have bound : (T:ℝ)^b ≤ (T:ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_le tp.le b1
  have le : ⌊(T:ℝ)^b⌋₊ ≤ T := by
    exact_mod_cast (Nat.floor_le (by positivity : 0 ≤ (T:ℝ)^b)).trans bound
  unfold windowSum prefixSum
  rw [← sum_sdiff_eq_sub (range_mono (by omega : ⌊(T:ℝ)^b⌋₊ + 1 ≤ T + 1))]
  refine sum_congr ?_ (fun _ _ => rfl)
  ext n
  have eq := Nat.le_floor_iff (n:=n) (by positivity : 0 ≤ (T:ℝ)^b)
  rw [mem_filter,mem_Icc,Finset.mem_sdiff,Finset.mem_range,Finset.mem_range,lt_iff_not_ge (a:=(T:ℝ)^b),← eq]
  omega

theorem window_limit (pos : ∀ n, 0 ≤ g n) (le : ∀ n, g n ≤ 1)
    (h : Residue (fun n => g n * Real.log n) a) (ap : 0 ≤ a)
    (c : ℕ) (zero : g c=0) (bp : 0 < b) (b1 : b < 1) :
    Tendsto (windowSum (fun n => g (c+n)) b) atTop (𝓝 (a * (-Real.log b))) := by
  obtain ⟨r,lim⟩ := shift_prefix pos le c zero
  have grow : Tendsto (fun T : ℕ => ⌊(T:ℝ)^b⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop bp).comp tendsto_natCast_atTop_atTop)
  have direct : Tendsto (windowSum g b) atTop (𝓝 (a * (-Real.log b))) :=
    reciprocal_limit pos h ap bp b1
  have total := direct.add (lim.sub (lim.comp grow))
  rw [sub_self,add_zero] at total
  apply total.congr'
  filter_upwards [eventually_gt_atTop 1] with T ht
  rw [window_eq _ ht b1.le,window_eq _ ht b1.le,Function.comp_apply]
  ring

end SafeMoments
#print axioms SafeMoments.window_limit
