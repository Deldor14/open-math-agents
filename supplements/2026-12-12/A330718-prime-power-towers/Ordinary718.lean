import Historic718
import A330718PrimePowers

namespace Ordinary718
open Finset Harmonic718 Tower718 A332786Lift OMA.S_oeis_a330718

theorem separate_last {p : ℕ} (hp : p.Prime) :
    total p = (∑ j ∈ Icc 1 (p-1), (2:ℚ)^j/j) +
      2*(((2:ℚ)^(p-1)-1)/p) - 2*∑ j ∈ Icc 1 (p-1), (1:ℚ)/j := by
  have pn : p-1+1=p := Nat.sub_add_cancel hp.one_le
  have step : (2:ℚ)^p = (2:ℚ)^(p-1)*2 := by rw [←pow_succ,pn]
  have pre : (∑ j ∈ Icc 1 (p-1), ((2:ℚ)^j-2)/j) =
      (∑ j ∈ Icc 1 (p-1), (2:ℚ)^j/j)-2*∑ j ∈ Icc 1 (p-1), (1:ℚ)/j := by
    rw [mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro j hj
    ring
  unfold total
  conv_lhs => rw [←pn,sum_Icc_succ_top (by omega : 1≤p-1+1)]
  rw [pn,pre,step]
  ring

/-- Prime-index A330718 congruence, including the sign and its unit coefficient. -/
theorem prime_congruence {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    Deep p 3 (total p - (p:ℚ)^2*bernoulli (p-3)/12) := by
  letI : Fact p.Prime := ⟨hp⟩
  have s : Deep p 3 _ := OMA.SunA330718.sn_main p hp h5
  have g : Deep p 3 _ := OMA.GlaisherA330718.gl_main p hp h5
  have d := s.sub (g.times_unit (deep_nat p 2))
  rw [separate_last hp]
  convert d using 1 <;> push_cast <;> ring

/-- Every ordinary prime base, with no numerical cutoff and with unbounded exponent. -/
theorem non_wolstenholme {p : ℕ} (hp : p.Prime) (h5 : 5≤p)
    (ordinary : ¬ (p:ℤ) ∣ (bernoulli (p-3)).num) :
    (∀ e : ℕ, 1≤e → padicValRat p (total (p^e)) = 3-(e:ℤ)) ∧
    ∀ e : ℕ, 2≤e → ¬ ((p^e:ℕ):ℤ)^2 ∣ a (p^e) := by
  letI : Fact p.Prime := ⟨hp⟩
  let B := bernoulli (p-3)
  have no : ¬ Deep p 1 B := by
    intro h
    apply ordinary
    have := (scale_test (e:=0) hp (by decide : 0<1) B).mpr (by simpa [Deep] using h)
    simpa using this
  have bz : B≠0 := fun h => no (Or.inl h)
  have blo := (HistoricCongruences718.bc_vs p hp h5).resolve_left bz
  have bhi : ¬ 1≤padicValRat p B := fun h => no (Or.inr h)
  have bv : padicValRat p B=0 := by change 0 ≤ padicValRat p B at blo;omega
  have nd : ¬ p ∣ 12 := by
    intro h
    have hh : p ∣ 2^2*3 := by norm_num;exact h
    rcases hp.dvd_mul.mp hh with t|t
    · have := Nat.le_of_dvd (by decide : 0<2) (hp.dvd_of_dvd_pow t);omega
    · have := Nat.le_of_dvd (by decide : 0<3) t;omega
  have tv : padicValRat p (12:ℚ)=0 := by
    change padicValRat p ((12:ℕ):ℚ)=0
    rw [padicValRat.of_nat,padicValNat.eq_zero_of_not_dvd nd];rfl
  let y := (p:ℚ)^2*B/12
  have pn : (p:ℚ)≠0 := by exact_mod_cast hp.ne_zero
  have yn : y≠0 := div_ne_zero (mul_ne_zero (pow_ne_zero _ pn) bz) (by norm_num)
  have v : padicValRat p y=2 := by
    rw [show y=(p:ℚ)^2*B/12 from rfl,padicValRat.div (mul_ne_zero (pow_ne_zero _ pn) bz) (by norm_num),
      padicValRat.mul (pow_ne_zero _ pn) bz,padicValRat.pow,padicValRat.self hp.one_lt,bv,tv]
    norm_num
  have diff : Deep p 3 (total p-y) := prime_congruence hp h5
  have low : Deep p 2 (total p) := by simpa only [sub_add_cancel] using (diff.weaken (by decide : (2:ℤ)≤3)).add (Or.inr v.ge)
  have high : ¬ Deep p 3 (total p) := by
    intro h
    have t := h.sub diff
    rw [sub_sub_cancel] at t
    have := t.resolve_left yn
    omega
  have nz : total p≠0 := fun h => high (Or.inl h)
  have lo := low.resolve_left nz
  have hi : ¬3≤padicValRat p (total p) := fun h => high (Or.inr h)
  constructor
  · intro e he
    have := (exact_tower h5 he nz (by omega)).2
    omega
  · intro e he pass
    have f := (square_iff_fifth h5).mp (square_of_power h5 he pass)
    have h := (scale_test (e:=0) hp (by decide : 0<5) (total p)).mp f
    simp only [pow_zero,one_mul,Nat.cast_zero,zero_add] at h
    have := h.resolve_left nz
    omega

/-- A failing prime-power index would produce a further Wolstenholme prime. -/
theorem necessary {p e : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) (he : 2 ≤ e)
    (passes : ((p^e:ℕ):ℤ)^2 ∣ a (p^e)) :
    (p:ℤ) ∣ (bernoulli (p-3)).num ∧ p≠16843 ∧ p≠2124679 ∧ (p:ℤ)^5 ∣ a p := by
  letI : Fact p.Prime := ⟨hp⟩
  refine ⟨?_,?_,?_,(square_iff_fifth h5).mp (square_of_power h5 he passes)⟩
  · by_contra h
    exact (non_wolstenholme hp h5 h).2 e he passes
  · rintro rfl
    exact Paired718.prime_16843.2 e he passes
  · rintro rfl
    exact Paired718.prime_2124679.2 e he passes

end Ordinary718
