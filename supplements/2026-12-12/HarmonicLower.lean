import PrimeSuccess

namespace SafeDensity
open Finset Filter Real Topology

noncomputable def trunc (f : ℕ → ℝ) (T : ℕ) (u : ℝ) :=
  ∑ n ∈ range (T+1), f n/(n:ℝ)^(1+u)

private theorem expTail (f : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ f n)
    (T : ℕ) (tp : 0 < T) (u : ℝ) (up : 0 < u) (wide : 16 ≤ u*Real.log T)
    (s1 : Summable (fun n => f n/(n:ℝ)^(1+u)))
    (s2 : Summable (fun n => f n/(n:ℝ)^(1+u/2))) :
    avg (1+u) f ≤ u*trunc f T u + 1/8*avg (1+u/2) f := by
  let g (n : ℕ) := f n/(n:ℝ)^(1+u)
  let h (n : ℕ) := f n/(n:ℝ)^(1+u/2)
  let S := (range (T+1) : Finset ℕ)
  let G := (S:Set ℕ).indicator g
  have sm : Summable G := s1.indicator _
  have bound (n : ℕ) : g n ≤ G n + 1/16*h n := by
    have pos := nonneg n
    by_cases small : n ∈ S
    · rw [show G n=g n from Set.indicator_of_mem small _]
      exact le_add_of_nonneg_right (by unfold h;positivity)
    have l : T < n := by unfold S at small;rw [mem_range] at small;omega
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have z : 16 ≤ (n:ℝ)^(u/2) := by
      rw [Real.rpow_def_of_pos np]
      have le := Real.log_le_log (show (0:ℝ)<T by exact_mod_cast tp)
        (show (T:ℝ) ≤ n by exact_mod_cast l.le)
      have big : 8 ≤ Real.log n*(u/2) := by
        linarith only [wide,mul_le_mul_of_nonneg_left le up.le]
      have pos4 := Real.add_one_le_exp 4
      have le8 := Real.exp_le_exp.mpr big
      rw [show (8:ℝ)=4+4 by norm_num,Real.exp_add] at le8
      nlinarith
    rw [show G n=0 from Set.indicator_of_notMem small _,zero_add]
    unfold g h
    rw [show 1+u=1+u/2+u/2 by ring,Real.rpow_add np,div_mul_eq_div_div]
    calc
      _ ≤ f n / (n:ℝ)^(1+u/2) / 16 := div_le_div_of_nonneg_left (by positivity) (by norm_num) z
      _ = _ := by ring
  have est := s1.tsum_le_tsum bound (sm.add (s2.mul_left (1/16)))
  rw [sm.tsum_add (s2.mul_left (1/16)),tsum_mul_left] at est
  have eq : ∑' n, G n = trunc f T u := by
    unfold G
    rw [tsum_eq_sum (s:=S) (fun n hn => Set.indicator_of_notMem hn _)]
    exact sum_congr rfl fun n hn => Set.indicator_of_mem hn _
  rw [eq] at est
  simp only [avg,add_sub_cancel_left]
  linarith only [mul_le_mul_of_nonneg_left est up.le]

private theorem diff (g : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ g n)
    (T : ℕ) (u : ℝ) (up : 0 < u) :
    u/2*trunc (fun n => g n*Real.log n) T u ≤ trunc g T (u/2) - trunc g T u := by
  simp only [trunc,mul_sum,← sum_sub_distrib]
  apply sum_le_sum
  intro n _
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [Real.zero_rpow (by linarith : 1+u≠0),Real.zero_rpow (by linarith : 1+u/2≠0)]
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  have e := Real.add_one_le_exp (Real.log n*(u/2))
  rw [← Real.rpow_def_of_pos np] at e
  have h := mul_le_mul_of_nonneg_left e
    (div_nonneg (nonneg n) (by positivity) : 0 ≤ g n / (n:ℝ)^(1+u))
  have eq : g n / (n:ℝ)^(1+u)*(n:ℝ)^(u/2) = g n / (n:ℝ)^(1+u/2) := by
    rw [show 1+u=1+u/2+u/2 by ring,Real.rpow_add np]
    field_simp
  rw [eq] at h
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

private theorem stages (g : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ g n) (a : ℝ) (ap : 0 < a)
    (res : Residue (fun n => g n*Real.log n) a) :
    ∃ J : ℕ, ∀ T : ℕ, 0 < T → ∀ m : ℕ, 16*2^(J+m) ≤ Real.log T →
      (m:ℝ)*(a/8) ≤ ∑ n ∈ range (T+1), g n/(n:ℝ) := by
  let f := fun n => g n*Real.log n
  let u := fun j : ℕ => (1/2:ℝ)^j
  have pos (j : ℕ) : 0 < u j := by unfold u;positivity
  have succ (j : ℕ) : u (j+1) = u j/2 := by unfold u;rw [pow_succ]; ring
  have tend : Tendsto (fun j => 1+u j) atTop (𝓝[>] (1:ℝ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    have le : Tendsto u atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    exact ⟨by simpa using le.const_add 1,Eventually.of_forall (fun j => lt_add_of_pos_right _ (pos j))⟩
  have both := (res.limit.comp tend).eventually
    (Ioo_mem_nhds (show a/2 < a by linarith) (show a < 2*a by linarith))
  obtain ⟨J,ok⟩ := eventually_atTop.1 both
  refine ⟨J,?_⟩
  intro T tp m wide
  have step (j : ℕ) (lo : J ≤ j) (hi : j < J+m) :
      a/8 ≤ trunc g T (u (j+1))-trunc g T (u j) := by
    have np (n : ℕ) : 0 ≤ f n := by
      by_cases z : n=0
      · simp [f,z]
      exact mul_nonneg (nonneg n) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))
    have span : 16 ≤ u j*Real.log T := by
      have l : (2:ℝ)^j ≤ 2^(J+m) := pow_le_pow_right₀ (by norm_num) hi.le
      unfold u
      rw [one_div,inv_pow,inv_mul_eq_div,le_div_iff₀ (by positivity)]
      linarith
    have bound := expTail f np T tp (u j) (pos j) span
      (res.summable (by linarith [pos j])) (res.summable (by linarith [pos j]))
    have l : a/2 < avg (1+u j) f := (ok _ lo).1
    have r : avg (1+u (j+1)) f < 2*a := (ok _ (by omega : J ≤ j+1)).2
    rw [succ] at r ⊢
    have delta := diff g nonneg T (u j) (pos j)
    change u j/2*trunc f T (u j) ≤ _ at delta
    linarith only [bound,l,r,delta]
  have inductionStep (k : ℕ) (le : k ≤ m) : (k:ℝ)*(a/8) ≤ trunc g T (u (J+k)) := by
    induction k with
    | zero =>
      rw [Nat.cast_zero,zero_mul]
      exact sum_nonneg (fun n _ => div_nonneg (nonneg n) (by positivity))
    | succ k ih =>
      rw [Nat.cast_succ,← add_assoc]
      linarith only [ih (by omega), step (J+k) (by omega) (by omega)]
  apply (inductionStep m le_rfl).trans
  apply sum_le_sum
  intro n _
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [Real.zero_rpow (by linarith [pos (J+m)] : 1+u (J+m) ≠ 0)]
  apply div_le_div_of_nonneg_left (nonneg n) (by positivity)
  simpa using Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ n by exact_mod_cast hn) (show (1:ℝ) ≤ 1+u (J+m) by linarith [pos (J+m)])

theorem reciprocal (g : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ g n) (a : ℝ) (ap : 0 < a)
    (res : Residue (fun n => g n*Real.log n) a) :
    ∀ᶠ T : ℕ in atTop, a/16*Real.log (Real.log T) ≤ ∑ n ∈ range (T+1), g n/(n:ℝ) := by
  obtain ⟨J,all⟩ := stages g nonneg a ap res
  have tend : Tendsto (fun t : ℕ => Real.log (Real.log t)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [tend.eventually (eventually_ge_atTop (2*((J:ℝ)+5))),eventually_ge_atTop 2]
    with T high tp
  let y := Real.log (Real.log T)
  let m := ⌊y⌋₊-(J+4)
  have size : 2*((J:ℝ)+5) ≤ y := high
  have p : 0 ≤ y := by linarith
  have n : J+4 ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast;linarith)
  have len : (m:ℝ) ≥ y/2 := by
    unfold m
    rw [Nat.cast_sub n,Nat.cast_add,Nat.cast_ofNat]
    linarith [Nat.lt_floor_add_one y]
  have span : 16*2^(J+m) ≤ Real.log T := by
    have eq : 4+(J+m)=⌊y⌋₊ := by unfold m;omega
    have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have l : 0 < Real.log T := Real.log_pos (by exact_mod_cast tp)
    calc
      _ = (2:ℝ)^⌊y⌋₊ := by rw [← eq,pow_add _ 4 (J+m)]; norm_num
      _ ≤ (Real.exp 1)^⌊y⌋₊ := pow_le_pow_left₀ (by norm_num) h _
      _ = Real.exp (↑⌊y⌋₊:ℝ) := by rw [← Real.exp_nat_mul,mul_one]
      _ ≤ Real.exp y := Real.exp_le_exp.mpr (Nat.floor_le p)
      _ = _ := Real.exp_log l
  exact le_trans (show a/16*y ≤ (m:ℝ)*(a/8) by nlinarith) (all T (by omega) m span)

end SafeDensity
#print axioms SafeDensity.reciprocal
