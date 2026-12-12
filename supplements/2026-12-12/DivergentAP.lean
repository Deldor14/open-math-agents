import WindowTheory

namespace HarmonicProgressions
open Filter Topology ArithmeticFunction.vonMangoldt

/-- Reciprocal primes in every reduced residue class have divergent sum. -/
theorem primes {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable fun n : ℕ => if n.Prime ∧ (n:ZMod q) = a then (n:ℝ)⁻¹ else 0 := by
  intro finite
  let f (x : ℝ) (n : ℕ) := (x-1) * (residueClass a n / (n:ℝ)^x)
  have lim (n : ℕ) : Tendsto (fun x => f x n) (𝓝[>] (1:ℝ)) (𝓝 0) := by
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [f]
    have cont : ContinuousAt (fun x => f x n) (1:ℝ) := by
      unfold f
      fun_prop (disch := positivity)
    simpa [ContinuousWithinAt,f] using (cont.continuousWithinAt (s:=Set.Ioi 1) :
      Tendsto (fun x => f x n) (𝓝[>] (1:ℝ)) (𝓝 (f 1 n)))
  have dom (x : ℝ) (hx : x ∈ Set.Ioc 1 2) (n : ℕ) :
      ‖f x n‖ ≤ (if n.Prime ∧ (n:ZMod q) = a then (n:ℝ)⁻¹ else 0) +
        (if n.Prime then 0 else residueClass a n) / n := by
    obtain ⟨lx,ux⟩ := hx
    have xp : 0 ≤ x-1 := by linarith
    have hn' := residueClass_nonneg a n
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ f x n from
      mul_nonneg xp (div_nonneg hn' (by positivity)))]
    by_cases pn : n.Prime
    · rw [if_pos pn,zero_div,add_zero]
      by_cases eq : (n:ZMod q)=a
      · rw [if_pos ⟨pn,eq⟩]
        have np : 0 < (n:ℝ) := by exact_mod_cast pn.pos
        have h1 : (x-1)*residueClass a n ≤ (n:ℝ)^(x-1) := by
          have h := (residueClass_le a n).trans ArithmeticFunction.vonMangoldt_le_log
          apply (mul_le_mul_of_nonneg_left h xp).trans
          rw [Real.rpow_def_of_pos np,mul_comm (x-1)]
          linarith [Real.add_one_le_exp (Real.log n * (x-1))]
        unfold f
        rw [← mul_div_assoc, show (n:ℝ)^x = (n:ℝ)^(x-1) * n by
          rw [← Real.rpow_add_one np.ne',sub_add_cancel]]
        rw [← one_div,div_mul_eq_div_div]
        apply div_le_div_of_nonneg_right _ np.le
        exact (div_le_one (by positivity)).mpr h1
      rw [if_neg (fun h => eq h.2)]
      simp [f,residueClass,Set.indicator,eq]
    rw [if_neg (fun h => pn h.1),if_neg pn,zero_add]
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [f]
    have exp : (n:ℝ) ≤ (n:ℝ)^x := by
      simpa using Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ n by exact_mod_cast hn) lx.le
    exact (mul_le_of_le_one_left (div_nonneg hn' (by positivity)) (by linarith : x-1 ≤ 1)).trans
      (div_le_div_of_nonneg_left hn' (by positivity) exp)
  have good : ∀ᶠ x in 𝓝[>] (1:ℝ), x ∈ Set.Ioc 1 2 :=
    Ioc_mem_nhdsGT (by norm_num)
  have h := tendsto_tsum_of_dominated_convergence (f:=f) (g:=fun _ => (0:ℝ))
    (finite.add (summable_residueClass_non_primes_div a)) lim (good.mono dom)
  simp only [tsum_zero] at h
  obtain ⟨C,c⟩ := LSeries_residueClass_lower_bound ha
  have b : Tendsto (fun x : ℝ => (q.totient:ℝ)⁻¹ - (x-1)*C)
      (𝓝[>] 1) (𝓝 ((q.totient:ℝ)⁻¹)) := by
    have l : Tendsto (fun x : ℝ => x) (𝓝[>] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using tendsto_const_nhds (x:=(q.totient:ℝ)⁻¹) |>.sub
      ((l.sub_const 1).mul_const C)
  have bad : (q.totient:ℝ)⁻¹ ≤ 0 := by
    apply le_of_tendsto_of_tendsto b h
    filter_upwards [good] with x hx
    have d := sub_pos.mpr hx.1
    have est := mul_le_mul_of_nonneg_left (c hx) d.le
    rw [mul_sub,mul_div_cancel₀ _ d.ne',← tsum_mul_left] at est
    exact est
  exact bad.not_gt (inv_pos.mpr (mod_cast q.totient.pos_of_neZero))

end HarmonicProgressions
#print axioms HarmonicProgressions.primes



namespace HarmonicProgressions
open SafeWindows Finset OMA.S_oeis_a066868
open scoped Classical

def Diverges (P : ℕ → Prop) : Prop :=
  ¬ Summable fun n : ℕ => if P n then (n:ℝ)⁻¹ else 0

theorem unbounded {P : ℕ → Prop} (d : Diverges P) (T : ℕ) :
    ∃ n > T, P n := by
  by_contra! h
  apply d
  apply (summable_nat_add_iff (T+1)).mp
  have no (i : ℕ) := h (i+(T+1)) (by omega)
  simp [no]

theorem pullback {P Q : ℕ → Prop} (d : Diverges P) (c T : ℕ)
    (imp : ∀ n > T, P (n+c) → Q n) : Diverges Q := by
  intro small
  apply d
  apply (summable_nat_add_iff (T+1+c)).mp
  have sm := (summable_nat_add_iff (T+1)).mpr small
  apply Summable.of_nonneg_of_le _ _ sm
  · intro i
    split <;> positivity
  intro i
  rw [← add_assoc i (T+1) c]
  by_cases hp : P (i+(T+1)+c)
  · rw [if_pos hp,if_pos (imp _ (by omega) hp)]
    rw [← one_div,← one_div]
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast (show i+(T+1) ≤ i+(T+1)+c by omega)
  rw [if_neg hp]
  split <;> positivity

theorem mono {P Q : ℕ → Prop} (d : Diverges P) (h : ∀ n, P n → Q n) : Diverges Q :=
  pullback d 0 0 (fun n _ => h n)

private theorem install (a m c : ℕ) (hm : 0 < m) (cp : (a+c).Coprime m)
    (A : Finset ℕ) (avoid : c ∉ A) :
    ∃ b M : ℕ, 0 < M ∧ (b+c).Coprime M ∧ ∀ n : ℕ, n ≡ b [MOD M] →
      n ≡ a [MOD m] ∧ ∀ x ∈ A, ∃ p : ℕ, p.Prime ∧ p ≤ M ∧ p ∣ n+x := by
  induction A using Finset.induction_on with
  | empty => exact ⟨a,m,hm,cp,fun n h => ⟨h,by simp⟩⟩
  | @insert x A _ ih =>
    simp only [mem_insert,not_or] at avoid
    obtain ⟨b,M,hM,hb,old⟩ := ih avoid.2
    obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (M+c+x+1)
    have cop : M.Coprime p :=
      (prime.coprime_iff_not_dvd.mpr (fun f => (Nat.le_of_dvd hM f).not_gt (by omega))).symm
    obtain ⟨r,rb,rx⟩ := Nat.chineseRemainder cop b (p-x)
    have z : r+x ≡ 0 [MOD p] := by
      have e := rx.add_right x
      rw [Nat.sub_add_cancel (by omega : x ≤ p)] at e
      exact e.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
    have reduced : (r+c).Coprime p := by
      apply Nat.coprime_comm.mpr
      apply prime.coprime_iff_not_dvd.mpr
      intro div
      have eq := ((Nat.modEq_zero_iff_dvd.mpr div).trans z.symm).add_left_cancel' r
      exact avoid.1 (eq.eq_of_lt_of_lt (by omega) (by omega))
    have co : (r+c).Coprime M := (rb.add_right c).gcd_eq.trans hb
    refine ⟨r,M*p,Nat.mul_pos hM prime.pos,Nat.coprime_mul_iff_right.mpr ⟨co,reduced⟩,?_⟩
    intro n e
    obtain ⟨na,earlier⟩ := old n ((e.of_dvd (dvd_mul_right M p)).trans rb)
    refine ⟨na,?_⟩
    intro y hy
    rcases mem_insert.mp hy with rfl|h
    · have hd := ((e.of_dvd (dvd_mul_left p M)).add_right y).trans z
      exact ⟨p,prime,Nat.le_mul_of_pos_left p hM,Nat.modEq_zero_iff_dvd.mp hd⟩
    obtain ⟨q,hq,hqm,div⟩ := earlier y h
    exact ⟨q,hq,hqm.trans (Nat.le_mul_of_pos_right M prime.pos),div⟩

theorem isolate (a m c H : ℕ) (hm : 0 < m) (cp : (a+c).Coprime m) :
    Diverges (fun n => n ≡ a [MOD m] ∧ (n+c).Prime ∧ ∀ x ≤ H, (n+x).Prime ↔ x=c) := by
  obtain ⟨b,M,hM,hb,ok⟩ := install a m c hm cp ((range (H+1)).erase c) (by simp)
  have : NeZero M := ⟨hM.ne'⟩
  have large : Diverges (fun q => q.Prime ∧ (q:ZMod M) = ↑(b+c)) := by
    intro small
    apply primes ((ZMod.isUnit_iff_coprime _ _).mpr hb)
    apply small.congr
    intro n
    by_cases h : n.Prime ∧ (n:ZMod M) = ↑(b+c) <;> simp [h]
  apply pullback large c M
  intro n hn h
  obtain ⟨prime,eq⟩ := h
  have mod := (ZMod.natCast_eq_natCast_iff (n+c) (b+c) M).mp eq
  obtain ⟨na,all⟩ := ok n (mod.add_right_cancel' _)
  refine ⟨na,prime,?_⟩
  intro x hx
  constructor
  · intro pr
    by_contra ne
    obtain ⟨p,hp,le,div⟩ := all x (mem_erase.mpr ⟨ne,mem_range.mpr (by omega)⟩)
    rcases (Nat.dvd_prime pr).mp div with h|h
    · exact hp.ne_one h
    omega
  · rintro rfl
    exact prime

theorem first_iff (a m j : ℕ) (hm : 0 < m) :
    Diverges (fun n => n ≡ a [MOD m] ∧ First n (j+1)) ↔
      (a+S (j+1)).Coprime m ∧ 0 < Nat.nth IsSafePrime j := by
  constructor
  · exact fun d => (SafeWindows.first_iff a m j hm).mp (unbounded d)
  rintro ⟨cp,pos⟩
  apply mono (isolate a m (S (j+1)) (S j) hm cp)
  rintro n ⟨na,pr,no⟩
  refine ⟨na,by omega,pr,?_⟩
  intro i _ hi hit
  have le := monoS (show i ≤ j by omega)
  have eq := (no _ le).mp hit
  rw [succS] at eq
  omega

end HarmonicProgressions
#print axioms HarmonicProgressions.first_iff
#print axioms HarmonicProgressions.isolate
