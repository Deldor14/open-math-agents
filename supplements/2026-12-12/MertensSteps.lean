import SmoothBound
namespace Primorial
open Finset Nat
open ArithmeticFunction.vonMangoldt
open SmoothWindow (A H hs firstMoment)

noncomputable def factor (p : ℕ) (u : ℝ) := (1-((p:ℝ)^(1+u))⁻¹)⁻¹
noncomputable def E (N : ℕ) (u : ℝ) := ∏ p ∈ N.primesLE, factor p u
noncomputable def V (N : ℕ) (t : ℝ) := ∑ p ∈ N.primesLE, Real.log p / (p:ℝ)^(1+t)

theorem base_pos {p : ℕ} (hp : p.Prime) {u : ℝ} (hu : 0 ≤ u) :
    0 < 1-((p:ℝ)^(1+u))⁻¹ := by
  apply sub_pos.mpr
  apply inv_lt_one_of_one_lt₀
  exact Real.one_lt_rpow (by exact_mod_cast hp.one_lt) (by linarith)

theorem Epos (N : ℕ) {u : ℝ} (hu : 0 ≤ u) : 0 < E N u :=
  Finset.prod_pos (fun _ hp => inv_pos.mpr (base_pos (Nat.prime_of_mem_primesLE hp) hu))

theorem Ebase (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∑ i ∈ Icc 1 N, ((i:ℝ)^(1+u))⁻¹ ≤ E N u := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => ((n:ℝ)^(1+u))⁻¹
      map_one' := by simp
      map_mul' := by
        intro a b
        rw [Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity),mul_inv] }
  have le {p : ℕ} (hp : p.Prime) : ‖f p‖ < 1 := by
    change ‖((p:ℝ)^(1+u))⁻¹‖ < 1
    rw [Real.norm_of_nonneg (by positivity)]
    exact sub_pos.mp (base_pos hp hu)
  have sm := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f:=f) le (N+1)).2
  have smooth (i : ℕ) (hi : i ∈ Icc 1 N) : i ∈ (N+1).smoothNumbers := by
    have pos : 0 < i := (mem_Icc.mp hi).1
    refine ⟨pos.ne',?_⟩
    intro p hp
    have dv := Nat.dvd_of_mem_primeFactorsList hp
    have l := Nat.le_of_dvd pos dv
    have h := (mem_Icc.mp hi).2
    omega
  let g : (i : ℕ) → i ∈ Icc 1 N → (N+1).smoothNumbers := fun i hi => ⟨i,smooth _ hi⟩
  let emb : ↥(Icc 1 N) ↪ (N+1).smoothNumbers :=
    ⟨fun i => g i i.property, fun _ _ e => Subtype.ext (congrArg (fun z : (N+1).smoothNumbers => z.val) e)⟩
  let S := (Icc 1 N).attach.map emb
  calc
    _ = ∑ n ∈ S, f n := by
      unfold S
      rw [sum_map,← sum_attach (Icc 1 N) (fun n => ((n:ℝ)^(1+u))⁻¹)]
      rfl
    _ ≤ E N u := sm.summable.sum_le_tsum S (fun n _ => by
      change 0 ≤ ((↑(n:ℕ):ℝ)^(1+u))⁻¹
      positivity) |>.trans_eq sm.tsum_eq

private theorem decay (u : ℝ) (hu : 0 < u) (n : ℕ) (hn : 0 < n) :
    ((n:ℝ)^u)⁻¹-((↑(n+1 : ℕ):ℝ)^u)⁻¹ ≤ u*((n:ℝ)^(1+u))⁻¹ := by
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  have r : 1-((n:ℝ)/((n:ℝ)+1))^u ≤ u/n := by
    have d := Real.add_one_le_exp (Real.log ((n:ℝ)/((n:ℝ)+1))*u)
    rw [← Real.rpow_def_of_pos (by positivity)] at d
    have l := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [Real.log_div p.ne' (by positivity)] at d
    rw [Real.log_div (by positivity) p.ne'] at l
    have eq : (((n:ℝ)+1)/n-1)*u=u/n := by field_simp;ring
    linarith only [d,mul_le_mul_of_nonneg_right l hu.le,eq]
  rw [Real.div_rpow p.le (by positivity),div_eq_mul_inv] at r
  have step := mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ ((n:ℝ)^u)⁻¹)
  rw [Nat.cast_add,Nat.cast_one,Real.rpow_add p,Real.rpow_one,mul_inv]
  have np : 0 < (n:ℝ)^u := by positivity
  rw [sub_mul,one_mul,mul_right_comm ((n:ℝ)^u),mul_inv_cancel₀ np.ne',one_mul,
    div_eq_mul_inv,mul_assoc] at step
  exact step

theorem E_low (N : ℕ) {u : ℝ} (hu : 0 < u) :
    1-((↑(N+1 : ℕ):ℝ)^u)⁻¹ ≤ u*E N u := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (Ebase N hu.le) hu.le)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (show 1 ≤ N+1 by omega),mul_add]
    linarith only [ih,decay u hu (N+1) (by omega)]

private theorem weighted {u : ℝ} (hu : 0 ≤ u) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ((n:ℝ)^(1+u))⁻¹ - ∑ n ∈ Icc 1 N, Λ n/(n:ℝ)^(1+u) ≤
      2 + (H N - A N - 2) / ((N:ℝ)^u) := by
  induction N with
  | zero => by_cases z : u=0 <;> norm_num [H,A,z,Real.zero_rpow]
  | succ N ih =>
    have inc : H (N+1) = H N + (↑(N+1 : ℕ):ℝ)⁻¹ := by
      rw [hs,hs,sum_Icc_succ_top (show 1 ≤ N+1 by omega)]
    have ac : A (N+1) = A N + Λ (N+1)*(↑(N+1 : ℕ):ℝ)⁻¹ := by
      rw [A,A,sum_Icc_succ_top (show 1 ≤ N+1 by omega)]
    have step : H N-A N-2 ≤ 0 := by
      by_cases z : N=0
      · norm_num [z,H,A]
      linarith [firstMoment N (by omega)]
    have est : ∑ n ∈ Icc 1 N, ((n:ℝ)^(1+u))⁻¹ - ∑ n ∈ Icc 1 N, Λ n/(n:ℝ)^(1+u) ≤
        2 + (H N-A N-2)/(↑(N+1 : ℕ):ℝ)^u := by
      by_cases z : N=0
      · norm_num [z,H,A]
      apply ih.trans
      apply add_le_add_right
      simpa only [neg_div,neg_le_neg_iff] using div_le_div_of_nonneg_left (neg_nonneg.mpr step)
        (by positivity : 0 < (N:ℝ)^u)
        (Real.rpow_le_rpow (by positivity) (show (N:ℝ) ≤ (↑(N+1 : ℕ):ℝ) by simp) hu)
    rw [sum_Icc_succ_top (show 1 ≤ N+1 by omega),sum_Icc_succ_top (show 1 ≤ N+1 by omega),
      inc,ac,Real.rpow_add (by positivity),Real.rpow_one,mul_inv]
    simp only [div_eq_mul_inv,mul_inv] at est ⊢
    linarith only [est]


noncomputable def excess (n : ℕ) := (if n.Prime then 0 else Λ n) / (n:ℝ)
noncomputable def loss := 2+∑' n, excess n

private theorem remainder (N : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∑ n ∈ Icc 1 N, ((n:ℝ)^(1+u))⁻¹ ≤ V N u + loss := by
  have sm : Summable excess := by
    apply (summable_residueClass_non_primes_div (0:ZMod 1)).congr
    intro n
    simp [excess,residueClass,Set.indicator,show (n:ZMod 1)=0 from Subsingleton.elim _ _]
  have pos (i : ℕ) : 0 ≤ excess i := by
    unfold excess
    split
    · simp
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg (by positivity)
  have tail : ∑ n ∈ Icc 1 N, Λ n/(n:ℝ)^(1+u) ≤ V N u + ∑' n, excess n := by
    rw [V,Nat.primesLE_eq_filter_Icc_one,sum_filter]
    apply le_trans _ (add_le_add_right (sm.sum_le_tsum (Icc 1 N) (fun n _ => pos n)) _)
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro n hn
    by_cases pr : n.Prime
    · simp [excess,pr,ArithmeticFunction.vonMangoldt_apply_prime pr]
    rw [if_neg pr,zero_add,excess,if_neg pr]
    have np : 0 < n := (mem_Icc.mp hn).1
    apply div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg (by positivity)
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show (1:ℝ) ≤ n by exact_mod_cast np) (show (1:ℝ) ≤ 1+u by linarith)
  have bound : H N-A N-2 ≤ 0 := by
    rcases N.eq_zero_or_pos with rfl|hn
    · norm_num [H,A]
    linarith [firstMoment N hn]
  have low := weighted hu N
  unfold loss
  linarith only [tail,low,div_nonpos_of_nonpos_of_nonneg bound
    (by positivity : 0 ≤ (N:ℝ)^u)]

theorem V_low (N : ℕ) {u : ℝ} (hu : 0 < u) :
    1-((↑(N+1 : ℕ):ℝ)^u)⁻¹ ≤ u*(V N u+loss) := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (remainder N hu.le) hu.le)
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (show 1 ≤ N+1 by omega),mul_add]
    linarith only [ih,decay u hu (N+1) (by omega)]

private theorem single (p : ℕ) (hp : p.Prime) {u δ : ℝ} (hu : 0 ≤ u) (hd : 0 < δ) :
    δ*(Real.log p / (p:ℝ)^(1+(u+δ))) ≤ Real.log (factor p u)-Real.log (factor p (u+δ)) := by
  let a := ((p:ℝ)^(1+u))⁻¹
  let b := ((p:ℝ)^(1+(u+δ)))⁻¹
  have pp : 0 < (p:ℝ) := by exact_mod_cast hp.pos
  have h : b*(Real.log p*δ+1) ≤ a := by
    have e := Real.add_one_le_exp (Real.log p*δ)
    rw [← Real.rpow_def_of_pos pp] at e
    apply (mul_le_mul_of_nonneg_left e (show 0 ≤ b by unfold b;positivity)).trans
    unfold a b
    rw [← add_assoc,Real.rpow_add pp,mul_inv,mul_assoc,inv_mul_cancel₀ (by positivity),mul_one]
  have non : 0 ≤ δ*(Real.log p / (p:ℝ)^(1+(u+δ))) :=
    mul_nonneg hd.le (div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (by positivity))
  have da : 0 < 1-a := base_pos hp hu
  have db : 0 < 1-b := base_pos hp (by linarith)
  have l := Real.log_le_sub_one_of_pos (div_pos da db)
  rw [Real.log_div da.ne' db.ne'] at l
  unfold factor
  rw [Real.log_inv,Real.log_inv]
  change _ ≤ -Real.log (1-a) - -Real.log (1-b)
  apply le_trans _ (show 1-(1-a)/(1-b) ≤ -Real.log (1-a) - -Real.log (1-b) by linarith)
  rw [le_sub_comm,div_le_iff₀ db,div_eq_mul_inv]
  have bn : 0 ≤ b := by unfold b; positivity
  change _ ≤ (1-δ*(Real.log p*b))*(1-b)
  rw [div_eq_mul_inv] at non
  change 0 ≤ δ*(Real.log p*b) at non
  linarith only [h,mul_nonneg non bn]

theorem increment (N : ℕ) {u δ : ℝ} (hu : 0 ≤ u) (hd : 0 < δ) :
    δ*V N (u+δ) ≤ Real.log (E N u)-Real.log (E N (u+δ)) := by
  have nz (t : ℝ) (ht : 0 ≤ t) (p : ℕ) (hp : p ∈ N.primesLE) : factor p t ≠ 0 :=
    (inv_pos.mpr (base_pos (Nat.prime_of_mem_primesLE hp) ht)).ne'
  rw [E,E,Real.log_prod (nz u hu),Real.log_prod (nz _ (by linarith)),← sum_sub_distrib,V,mul_sum]
  exact sum_le_sum fun p hp => single p (Nat.prime_of_mem_primesLE hp) hu hd

end Primorial
#print axioms Primorial.increment
#print axioms Primorial.V_low
#print axioms Primorial.E_low
