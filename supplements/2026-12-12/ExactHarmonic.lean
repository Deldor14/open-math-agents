import HarmonicLower

namespace SafeDensity
open Finset Filter Real Topology

noncomputable def primitive (g : ℕ → ℝ) (T : ℕ) (x : ℝ) := trunc g T (Real.exp (-x))
noncomputable def slope (g : ℕ → ℝ) (T : ℕ) (x : ℝ) :=
  Real.exp (-x)*trunc (fun n => g n*Real.log n) T (Real.exp (-x))

theorem derivative (g : ℕ → ℝ) (T : ℕ) (x : ℝ) :
    HasDerivAt (primitive g T) (slope g T x) x := by
  unfold slope
  rw [trunc,mul_sum]
  unfold primitive trunc
  apply HasDerivAt.fun_sum (A:=fun n x => g n/(n:ℝ)^(1+Real.exp (-x)))
  intro n _
  rcases n.eq_zero_or_pos with rfl|hn
  · have zero (y : ℝ) : (0:ℝ)^(1+Real.exp (-y))=0 := Real.zero_rpow (by positivity)
    simp only [Nat.cast_zero,zero,div_zero,mul_zero]
    exact hasDerivAt_const _ _
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have du := ((hasDerivAt_id' x).neg.exp).const_add (1:ℝ)
  have dn := du.const_rpow p
  have z := (hasDerivAt_const x (g n)).div dn (by positivity)
  convert! z using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

private theorem tail (f : ℕ → ℝ) (nonneg : ∀ n, 0 ≤ f n)
    (T : ℕ) (tp : 0 < T) (u : ℝ) (up : 0 < u) (B : ℝ)
    (wide : B ≤ u*Real.log T)
    (s1 : Summable (fun n => f n/(n:ℝ)^(1+u)))
    (s2 : Summable (fun n => f n/(n:ℝ)^(1+u/2))) :
    avg (1+u) f ≤ u*trunc f T u + 2/Real.exp (B/2)*avg (1+u/2) f := by
  let g (n : ℕ) := f n/(n:ℝ)^(1+u)
  let h (n : ℕ) := f n/(n:ℝ)^(1+u/2)
  let S := (range (T+1) : Finset ℕ)
  let G := (S:Set ℕ).indicator g
  have sm : Summable G := s1.indicator _
  let M := Real.exp (B/2)
  have mp : 0 < M := Real.exp_pos _
  have bound (n : ℕ) : g n ≤ G n + 1/M*h n := by
    have pos := nonneg n
    by_cases small : n ∈ S
    · rw [show G n=g n from Set.indicator_of_mem small _]
      exact le_add_of_nonneg_right (by unfold h;positivity)
    have l : T < n := by unfold S at small;rw [mem_range] at small;omega
    have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have z : M ≤ (n:ℝ)^(u/2) := by
      rw [Real.rpow_def_of_pos np]
      apply Real.exp_le_exp.mpr
      have le := Real.log_le_log (show (0:ℝ) < T by exact_mod_cast tp)
        (show (T:ℝ) ≤ n by exact_mod_cast l.le)
      linarith only [wide,mul_le_mul_of_nonneg_left le up.le]
    rw [show G n=0 from Set.indicator_of_notMem small _,zero_add]
    unfold g h
    rw [show 1+u=1+u/2+u/2 by ring,Real.rpow_add np,div_mul_eq_div_div]
    calc
      _ ≤ f n / (n:ℝ)^(1+u/2) / M := div_le_div_of_nonneg_left (by positivity) mp z
      _ = _ := by ring
  have est := s1.tsum_le_tsum bound (sm.add (s2.mul_left (1/M)))
  rw [sm.tsum_add (s2.mul_left (1/M)),tsum_mul_left] at est
  have eq : ∑' n, G n = trunc f T u := by
    unfold G
    rw [tsum_eq_sum (s:=S) (fun n hn => Set.indicator_of_notMem hn _)]
    exact sum_congr rfl fun n hn => Set.indicator_of_mem hn _
  rw [eq] at est
  change _ ≤ _ + 2/M*_
  simp only [g,avg,add_sub_cancel_left,div_eq_mul_inv] at est ⊢
  linarith only [mul_le_mul_of_nonneg_left est up.le]

private theorem weighted_nonneg {g : ℕ → ℝ} (pos : ∀ n, 0 ≤ g n) (n : ℕ) :
    0 ≤ g n*Real.log n := by
  by_cases z : n=0
  · simp [z]
  exact mul_nonneg (pos n) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))

private theorem slope_le {g : ℕ → ℝ} (pos : ∀ n, 0 ≤ g n) {a : ℝ}
    (res : Residue (fun n => g n*Real.log n) a) (T : ℕ) (x : ℝ) :
    slope g T x ≤ avg (1+Real.exp (-x)) (fun n => g n*Real.log n) := by
  unfold slope avg
  rw [add_sub_cancel_left]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  exact (res.summable (by simp [Real.exp_pos])).sum_le_tsum _
    (fun n _ => div_nonneg (weighted_nonneg pos n) (by positivity))

private theorem primitive_le {g : ℕ → ℝ} (pos : ∀ n, 0 ≤ g n) (T : ℕ) (x : ℝ) :
    primitive g T x ≤ ∑ n ∈ range (T+1), g n/(n:ℝ) := by
  unfold primitive trunc
  apply sum_le_sum
  intro n _
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [Real.zero_rpow (show 1+Real.exp (-x)≠0 by positivity)]
  apply div_le_div_of_nonneg_left (pos n) (by positivity)
  simpa using Real.rpow_le_rpow_of_exponent_le
    (show (1:ℝ) ≤ n by exact_mod_cast hn) (show (1:ℝ) ≤ 1+Real.exp (-x) by linarith [Real.exp_pos (-x)])

private theorem endUpper {g : ℕ → ℝ} (pos : ∀ n, 0 ≤ g n) (T : ℕ) (tp : 1 < T) :
    let l := Real.log (Real.log T)
    ∑ n ∈ range (T+1), g n/(n:ℝ) ≤ primitive g T l + Real.exp 1 * slope g T l := by
  intro l
  let u := Real.exp (-l)
  have up : 0 < u := Real.exp_pos _
  have tp' := Real.log_pos (show (1:ℝ) < T by exact_mod_cast tp)
  have eq : u*Real.log T=1 := by
    unfold u l
    rw [Real.exp_neg,Real.exp_log tp',inv_mul_cancel₀ tp'.ne']
  unfold primitive slope trunc
  rw [mul_sum,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have le : n ≤ T := Nat.lt_succ_iff.mp (mem_range.mp hn)
  rcases n.eq_zero_or_pos with rfl|hp
  · simp [Real.zero_rpow (show 1+Real.exp (-l)≠0 by positivity)]
  have np : 0 < (n:ℝ) := by exact_mod_cast hp
  have h := Real.log_le_log np (show (n:ℝ) ≤ T by exact_mod_cast le)
  have nl := Real.log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hp)
  have r : Real.log n*u ≤ 1 := by linarith only [eq,mul_le_mul_of_nonneg_left h up.le]
  have z : (n:ℝ)^u ≤ 1+Real.exp 1*(u*Real.log n) := by
    rw [Real.rpow_def_of_pos np]
    have low := Real.add_one_le_exp (-(Real.log n*u))
    rw [Real.exp_neg] at low
    have first := mul_le_mul_of_nonneg_right low (Real.exp_pos (Real.log n*u)).le
    rw [inv_mul_cancel₀ (Real.exp_pos _).ne'] at first
    linarith only [first,mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr r) (mul_nonneg up.le nl)]
  change _ ≤ g n/(n:ℝ)^(1+u)+Real.exp 1*(u*(g n*Real.log n/(n:ℝ)^(1+u)))
  rw [Real.rpow_add np,Real.rpow_one]
  have est := mul_le_mul_of_nonneg_left z (pos n)
  field_simp
  linarith only [est]

private theorem derivative_est {g : ℕ → ℝ} (pos : ∀ n, 0 ≤ g n) {a : ℝ} (ap : 0 ≤ a)
    (res : Residue (fun n => g n*Real.log n) a) {ε : ℝ} (hp : 0 < ε) :
    ∃ B J : ℝ, ∀ T : ℕ, 1 < T → ∀ x : ℝ, J ≤ x →
      slope g T x ≤ a+ε ∧ (x ≤ Real.log (Real.log T)-B → a-ε ≤ slope g T x) := by
  let f (n : ℕ) := g n*Real.log n
  have t : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have t1 : Tendsto (fun x : ℝ => 1+Real.exp (-x)) atTop (𝓝[>] 1) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using t.const_add 1,
      Eventually.of_forall (fun _ => lt_add_of_pos_right _ (Real.exp_pos _))⟩
  have t2 : Tendsto (fun x : ℝ => 1+Real.exp (-x)/2) atTop (𝓝[>] 1) := by
    exact tendsto_nhdsWithin_iff.mpr ⟨by simpa using (t.div_const 2).const_add 1,
      Eventually.of_forall (fun x : ℝ => lt_add_of_pos_right 1 (by positivity : 0 < Real.exp (-x)/2))⟩
  obtain ⟨J,both⟩ := eventually_atTop.1 (((res.limit.comp t1).eventually
    (Ioo_mem_nhds (show a-ε/2 < a by linarith) (show a < a+ε by linarith))).and
      ((res.limit.comp t2).eventually (gt_mem_nhds (show a < a+1 by linarith))))
  let M := 8*(a+1)/ε
  have mp : 0 < M := by unfold M; positivity
  have cut : 2/Real.exp (M/2)*(a+1) ≤ ε/2 := by
    have le : M/2 ≤ Real.exp (M/2) := by linarith [Real.add_one_le_exp (M/2)]
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    apply le_trans _ (mul_le_mul_of_nonneg_left le (by positivity : 0 ≤ ε/2))
    unfold M
    field_simp <;> norm_num
  refine ⟨Real.log M,J,?_⟩
  intro T tp x high
  have u := Real.exp_pos (-x)
  have p := Real.log_pos (show (1:ℝ) < T by exact_mod_cast tp)
  obtain ⟨⟨lo,hi⟩,hi2⟩ := both x high
  change a-ε/2 < avg (1+Real.exp (-x)) f at lo
  change avg (1+Real.exp (-x)/2) f < a+1 at hi2
  refine ⟨(slope_le pos res T x).trans hi.le,?_⟩
  intro bound
  have wide : M ≤ Real.exp (-x) * Real.log T := by
    apply (Real.log_le_log_iff mp (by positivity)).mp
    rw [Real.log_mul (by positivity) p.ne',Real.log_exp]
    linarith
  have est := tail f (weighted_nonneg pos) T (by omega) _ u M wide
    (res.summable (by linarith)) (res.summable (by linarith))
  change a-ε ≤ Real.exp (-x) * trunc f T (Real.exp (-x))
  linarith only [lo,est,cut,hp,mul_le_mul_of_nonneg_left hi2.le
    (show 0 ≤ 2/Real.exp (M/2) by positivity)]

private theorem mvt (g : ℕ → ℝ) (T : ℕ) (u v : ℝ) (h : u < v) :
    ∃ t ∈ Set.Ioo u v, primitive g T v - primitive g T u = slope g T t*(v-u) := by
  obtain ⟨t,mem,eq⟩ := exists_hasDerivAt_eq_slope (primitive g T) (slope g T) h
    (fun x _ => (derivative g T x).continuousAt.continuousWithinAt)
    (fun x _ => derivative g T x)
  exact ⟨t,mem,((eq_div_iff (by linarith : v-u ≠ 0)).mp eq).symm⟩

theorem harmonicLimit (g : ℕ → ℝ) (pos : ∀ n, 0 ≤ g n) (le : ∀ n, g n ≤ 1) {a : ℝ}
    (ap : 0 ≤ a) (res : Residue (fun n => g n*Real.log n) a) :
    Tendsto (fun T : ℕ => (∑ n ∈ range (T+1), g n/(n:ℝ))/Real.log (Real.log T)) atTop (𝓝 a) := by
  have grow : Tendsto (fun T : ℕ => Real.log (Real.log T)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  apply tendsto_order.mpr
  constructor
  · intro b bl
    let ε := (a-b)/2
    have hp : 0 < ε := by unfold ε;linarith
    obtain ⟨B,J,ok⟩ := derivative_est pos ap res hp
    have gap : 0 < a-ε-b := by unfold ε;linarith
    filter_upwards [eventually_ge_atTop 2,grow.eventually (eventually_gt_atTop 0),
      grow.eventually (eventually_gt_atTop (J+B)),
      grow.eventually (eventually_gt_atTop ((a-ε)*(B+J)/(a-ε-b)))] with T tp p large huge
    let L := Real.log (Real.log T)
    have h : J < L-B := by unfold L;linarith
    obtain ⟨t,mem,eq⟩ := mvt g T J (L-B) h
    have low := (ok T tp t mem.1.le).2 mem.2.le
    have start : 0 ≤ primitive g T J := by unfold primitive trunc; exact sum_nonneg (fun n _ => div_nonneg (pos n) (by positivity))
    rw [lt_div_iff₀ p]
    apply lt_of_lt_of_le _ (primitive_le pos T (L-B))
    change b*L < _
    change (a-ε)*(B+J)/(a-ε-b) < L at huge
    linarith only [eq,start,mul_le_mul_of_nonneg_right low (sub_pos.mpr h).le,
      (div_lt_iff₀ gap).mp huge]
  intro b bl
  let ε := (b-a)/2
  have hp : 0 < ε := by unfold ε;linarith
  obtain ⟨B,J,ok⟩ := derivative_est pos ap res hp
  have gap : 0 < b-(a+ε) := by unfold ε;linarith
  let Z := ∑' n : ℕ, 1/(n:ℝ)^(1+Real.exp (-J))
  have sm := Real.summable_one_div_nat_rpow.mpr (show 1 < 1+Real.exp (-J) by linarith [Real.exp_pos (-J)])
  have start (T : ℕ) : primitive g T J ≤ Z := by
    apply le_trans _ (sm.sum_le_tsum (range (T+1)) (fun n _ => by positivity))
    unfold primitive trunc
    exact sum_le_sum (fun n _ => div_le_div_of_nonneg_right (le n) (by positivity))
  let C := Z - (a+ε)*J + Real.exp 1*(a+ε)
  filter_upwards [eventually_ge_atTop 2,grow.eventually (eventually_gt_atTop 0),
    grow.eventually (eventually_gt_atTop J),grow.eventually (eventually_gt_atTop (C/(b-(a+ε))))]
    with T tp p large huge
  let L := Real.log (Real.log T)
  obtain ⟨t,mem,eq⟩ := mvt g T J L large
  have upper := (ok T tp t mem.1.le).1
  have fin := (ok T tp L large.le).1
  rw [div_lt_iff₀ p]
  apply lt_of_le_of_lt (endUpper pos T tp)
  change primitive g T L + Real.exp 1*slope g T L < b*L
  change C/(b-(a+ε)) < L at huge
  change J < L at large
  unfold C at huge
  linarith only [eq,start T,mul_le_mul_of_nonneg_right upper (sub_pos.mpr large).le,
    mul_le_mul_of_nonneg_left fin (Real.exp_pos 1).le,(div_lt_iff₀ gap).mp huge]

end SafeDensity
#print axioms SafeDensity.harmonicLimit
