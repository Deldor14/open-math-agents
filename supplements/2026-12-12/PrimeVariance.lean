import DivergentAP

namespace SafeDensity
open Filter Topology Finset
open ArithmeticFunction.vonMangoldt

noncomputable def avg (x : ℝ) (f : ℕ → ℝ) := (x-1)*∑' n, f n / (n:ℝ)^x

structure Residue (f : ℕ → ℝ) (a : ℝ) : Prop where
  summable : ∀ {x : ℝ}, 1 < x → Summable (fun n => f n / (n:ℝ)^x)
  limit : Tendsto (fun x => avg x f) (𝓝[>] (1:ℝ)) (𝓝 a)

variable {f g : ℕ → ℝ} {a b : ℝ}

theorem right : ∀ᶠ x in 𝓝[>] (1:ℝ), 1 < x := self_mem_nhdsWithin

theorem Residue.sub (hf : Residue f a) (hg : Residue g b) :
    Residue (fun n => f n - g n) (a-b) where
  summable := by
    intro x hx
    simp only [sub_div]
    exact (hf.summable hx).sub (hg.summable hx)
  limit := by
    apply (hf.limit.sub hg.limit).congr'
    filter_upwards [right] with x hx
    simp only [avg,sub_div,(hf.summable hx).tsum_sub (hg.summable hx),mul_sub]

theorem Residue.add (hf : Residue f a) (hg : Residue g b) :
    Residue (fun n => f n + g n) (a+b) where
  summable := by
    intro x hx
    simp only [add_div]
    exact (hf.summable hx).add (hg.summable hx)
  limit := by
    apply (hf.limit.add hg.limit).congr'
    filter_upwards [right] with x hx
    simp only [avg,add_div,(hf.summable hx).tsum_add (hg.summable hx),mul_add]

theorem Residue.scale (hf : Residue f a) (c : ℝ) :
    Residue (fun n => c*f n) (c*a) where
  summable := by
    intro x hx
    simp only [mul_div_assoc]
    exact (hf.summable hx).mul_left _
  limit := by
    apply (hf.limit.const_mul c).congr'
    filter_upwards [right] with x _
    simp only [avg,mul_div_assoc,tsum_mul_left]
    ring

theorem residue_sum {ι : Type*} (I : Finset ι) (F : ι → ℕ → ℝ) (A : ι → ℝ)
    (h : ∀ i ∈ I, Residue (F i) (A i)) :
    Residue (fun n => ∑ i ∈ I, F i n) (∑ i ∈ I, A i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact ⟨by simp,by simp [avg]⟩
  | @insert i I hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih (fun j hj => h j (mem_insert_of_mem hj)))

theorem tiny (hf : Summable (fun n => f n / (n:ℝ))) : Residue f 0 := by
  have dom (x : ℝ) (hx : 1 < x) (n : ℕ) :
      ‖f n/(n:ℝ)^x‖ ≤ ‖f n/(n:ℝ)‖ := by
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [Real.zero_rpow (by linarith : x ≠ 0)]
    simp only [norm_div,Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) x),
      Real.norm_of_nonneg (Nat.cast_nonneg n)]
    have exp : (n:ℝ) ≤ (n:ℝ)^x := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by exact_mod_cast hn) hx.le
    exact div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) exp
  have lim (n : ℕ) : Tendsto (fun x : ℝ => f n/(n:ℝ)^x) (𝓝[>] 1) (𝓝 (f n/(n:ℝ))) := by
    rcases n.eq_zero_or_pos with rfl|hn
    · apply (tendsto_const_nhds (x:=(f 0/(↑(0:ℕ):ℝ)))).congr'
      filter_upwards [right] with x hx
      simp [Real.zero_rpow (by linarith : x ≠ 0)]
    have c : ContinuousAt (fun x : ℝ => f n/(n:ℝ)^x) 1 := by fun_prop (disch := positivity)
    simpa [ContinuousWithinAt] using c.continuousWithinAt (s:=Set.Ioi 1)
  have limit := tendsto_tsum_of_dominated_convergence (f:=fun x : ℝ => fun n => f n/(n:ℝ)^x)
    (g:=fun n => f n/(n:ℝ)) hf.norm lim (right.mono dom)
  have h : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  exact ⟨fun hx => Summable.of_norm_bounded hf.norm (dom _ hx),by simpa [avg] using (h.sub_const 1).mul limit⟩

private theorem series {q : ℕ} [NeZero q] {r : ZMod q} (hr : IsUnit r) {x : ℝ} (hx : 1 < x) :
    ∑' n, residueClass r n/(n:ℝ)^x =
      (LFunctionResidueClassAux r x).re + (q.totient:ℝ)⁻¹/(x-1) := by
  open Complex LSeries in
    refine ofReal_injective ?_
    simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
      ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
    rw [← LFunctionResidueClassAux_real hr hx, eqOn_LFunctionResidueClassAux hr
      (show (x:ℂ) ∈ {s : ℂ | 1 < s.re} by simpa using hx),sub_add_cancel]
    unfold LSeries
    apply tsum_congr
    intro n
    by_cases hz : n=0
    · simp [hz]
    rw [term_of_ne_zero hz]

theorem mangoldt {q : ℕ} [NeZero q] {r : ZMod q} (hr : IsUnit r) :
    Residue (residueClass r) (q.totient:ℝ)⁻¹ := by
  refine ⟨fun hx => LSeries.summable_real_of_abscissaOfAbsConv_lt
    ((abscissaOfAbsConv_residueClass_le_one r).trans_lt (by exact_mod_cast hx)),?_⟩
  have h : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have cont : Tendsto (fun x : ℝ => (LFunctionResidueClassAux r x).re) (𝓝[>] 1)
      (𝓝 (LFunctionResidueClassAux r 1).re) := by
    have e : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[>] 1) (𝓝[ {s : ℂ | 1 ≤ s.re} ] 1) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp h,?_⟩
      filter_upwards [right] with x hx
      exact hx.le
    exact Complex.continuous_re.continuousAt.tendsto.comp
      ((continuousOn_LFunctionResidueClassAux r 1 (by simp)).tendsto.comp e)
  have lim := ((h.sub_const 1).mul cont).add_const (q.totient:ℝ)⁻¹
  rw [sub_self,zero_mul,zero_add] at lim
  apply lim.congr'
  filter_upwards [right] with x hx
  rw [avg,series hr hx,mul_add,mul_div_cancel₀ _ (sub_pos.mpr hx).ne']

noncomputable def primeLog (n : ℕ) := if n.Prime then Real.log n else 0
noncomputable def ap (m a n : ℕ) := if n ≡ a [MOD m] then primeLog n else 0

theorem progression (m a : ℕ) (hm : 0 < m) (cp : a.Coprime m) :
    Residue (ap m a) (m.totient:ℝ)⁻¹ := by
  have : NeZero m := ⟨hm.ne'⟩
  have h := (mangoldt ((ZMod.isUnit_iff_coprime _ _).mpr cp)).sub
    (tiny (f:=fun n => if n.Prime then 0 else residueClass (a:ZMod m) n)
      (summable_residueClass_non_primes_div (a:ZMod m)))
  rw [sub_zero] at h
  convert h using 1
  funext n
  by_cases hp : n.Prime
  · simp [ap,primeLog,residueClass,Set.indicator,hp,ArithmeticFunction.vonMangoldt_apply_prime hp,
      ZMod.natCast_eq_natCast_iff]
  simp [ap,primeLog,hp]

theorem total : Residue primeLog 1 := by
  have e : ap 1 0 = primeLog := by funext n; simp [ap,Nat.modEq_one]
  simpa [e] using progression 1 0 (by decide) (by decide)

end SafeDensity
#print axioms SafeDensity.progression
#print axioms SafeDensity.total

namespace SafeDensity
open Filter Topology Finset

noncomputable def rho (p : ℕ) := (p.totient:ℝ)⁻¹
noncomputable def center (d p n : ℕ) : ℝ := (if n ≡ d [MOD p] then (1:ℝ) else 0)-rho p
noncomputable def square (d : ℕ) (P : Finset ℕ) (n : ℕ) :=
  (∑ p ∈ P, center d p n)^2 * primeLog n

theorem Residue.replace {f g : ℕ → ℝ} {a b : ℝ} (h : Residue f a) (eq : ∀ n, f n = g n)
    (val : a=b) : Residue g b := (funext eq) ▸ val ▸ h

private theorem cr (d p : ℕ) (h : p.Prime ∧ d < p) (dp : 0 < d) :
    d.Coprime p := (h.1.coprime_iff_not_dvd.mpr (fun f => h.2.not_ge (Nat.le_of_dvd dp f))).symm

theorem offDiagonal (d p q : ℕ) (dp : 0 < d) (hp : p.Prime ∧ d < p) (hq : q.Prime ∧ d < q)
    (ne : p ≠ q) :
    Residue (fun n => center d p n * center d q n * primeLog n) 0 := by
  have pq := (Nat.coprime_primes hp.1 hq.1).mpr ne
  have h := progression (p*q) d (Nat.mul_pos hp.1.pos hq.1.pos)
    (Nat.coprime_mul_iff_right.mpr ⟨cr d p hp dp,cr d q hq dp⟩)
  have f := progression p d hp.1.pos (cr d p hp dp)
  have g := progression q d hq.1.pos (cr d q hq dp)
  apply (((h.sub (f.scale (rho q))).sub (g.scale (rho p))).add (total.scale (rho p*rho q))).replace
  · intro n
    simp only [ap,center,← Nat.modEq_and_modEq_iff_modEq_mul pq]
    by_cases pa : n ≡ d [MOD p] <;> by_cases qa : n ≡ d [MOD q] <;> simp [pa,qa] <;> ring
  simp only [rho,Nat.totient_mul pq,Nat.cast_mul,mul_inv]
  ring

theorem diagonal (d p : ℕ) (dp : 0 < d) (hp : p.Prime ∧ d < p) :
    Residue (fun n => center d p n * center d p n * primeLog n) (rho p-(rho p)^2) := by
  have f := progression p d hp.1.pos (cr d p hp dp)
  apply ((f.scale (1-2*rho p)).add (total.scale (rho p^2))).replace
  · intro n
    by_cases pa : n ≡ d [MOD p]
    · simp only [ap,center,if_pos pa]; ring
    simp only [ap,center,if_neg pa]; ring
  unfold rho
  ring

theorem variance (d : ℕ) (P : Finset ℕ) (dp : 0 < d) (good : ∀ p ∈ P, p.Prime ∧ d < p) :
    Residue (square d P) (∑ p ∈ P, (rho p-rho p^2)) := by
  have row (p : ℕ) (hp : p ∈ P) :
      Residue (fun n => ∑ q ∈ P, center d p n * center d q n * primeLog n)
        (rho p-rho p^2) := by
    have e : ∑ q ∈ P, (if p=q then rho p-rho p^2 else 0) = rho p-rho p^2 := by simp [hp]
    apply (residue_sum P (fun q n => center d p n * center d q n * primeLog n)
      (fun q => if p=q then rho p-rho p^2 else 0) ?_).replace (fun _ => rfl) e
    intro q hq
    by_cases h : p=q
    · subst q
      rw [if_pos rfl]
      exact diagonal d p dp (good p hp)
    rw [if_neg h]
    exact offDiagonal d p q dp (good p hp) (good q hq) h
  apply (residue_sum P (fun p n => ∑ q ∈ P, center d p n * center d q n * primeLog n)
      (fun p => rho p-rho p^2) row).replace _ rfl
  intro n
  unfold square
  rw [pow_two,sum_mul,sum_mul]
  apply sum_congr rfl
  intro p _
  rw [mul_sum,sum_mul]

end SafeDensity
#print axioms SafeDensity.variance
