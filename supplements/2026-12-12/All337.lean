import OMAStatements.S_oeis_a337121
import Mathlib
set_option autoImplicit false
set_option relaxedAutoImplicit false
section




/- A337121. Extension of Deldor14's SimultaneousEscape.
   The cyclotomic step adapts Riccardo Brasca's proof (Apache 2.0) at
   https://github.com/leanprover-community/mathlib4/blob/0df444a360eaa60ab8c11dca51a86af692955474/Mathlib/NumberTheory/PrimesCongruentOne.lean
   Here the base is the modulus itself. We need an upper bound on the prime.
   Single lcm version for Lean 4.33.1. No dependency on the conjectured theorem. -/

namespace ShortEscape
open OMA.S_oeis_a337121 Polynomial Nat

theorem small_dvd {a n : ℕ} (ha : 0 < a) (hn : a ≤ n) : a ∣ Nat.lcmUpto n := by
  unfold Nat.lcmUpto
  exact Finset.dvd_lcm (f := id) (b := a) (Finset.mem_Icc.mpr ⟨ha, hn⟩)

theorem factor_bounds {d : ℕ} (h : 0 < d) : 1 ≤ M d ∧ M d ≤ d := by
  refine ⟨le_max_left _ _,max_le (by omega) ?_⟩
  apply Finset.sup_le
  intro p hp
  exact Nat.le_of_mem_primeFactors (Finset.mem_filter.mp hp).1

/-- On one full arithmetic progression the larger summand of any bounded-gap candidate is composite. -/
theorem obstruction (D P : ℕ) (large : 1 < P)
    (progression : P ≡ 1 [MOD 2*Nat.lcmUpto D])
    {x y : ℕ} (lt : y < x) (eq : x+y=P+M (x-y)) (hx : x.Prime) : D < x-y := by
  by_contra! bounded
  obtain ⟨j,hj⟩ := progression.symm.dvd'
  let A := Nat.lcmUpto D*j
  rw [Nat.mul_assoc] at hj
  have pform : P=1+2*A := by dsimp only [A]; omega
  obtain ⟨hm,hM⟩ := factor_bounds (d:=x-y) (by omega)
  let u := x-A
  have hsum : 2*x=P+(x-y)+M (x-y) := by omega
  have hu : 2*u=1+(x-y)+M (x-y) := by dsimp only [u]; omega
  have dF : u ∣ Nat.lcmUpto D := small_dvd (by omega) (by omega)
  have duA : u ∣ A := dvd_mul_of_dvd_left dF j
  have dx : u ∣ x := by
    rw [show x=A+u by dsimp only [u]; omega]
    exact dvd_add duA (dvd_refl _)
  rcases (Nat.dvd_prime hx).mp dx with e|e <;> dsimp only [u] at * <;> omega


theorem cyclotomic_bound (k : ℕ) (hk1 : 1 < k) :
    ∃ p : ℕ, p.Prime ∧ k < p ∧ p < k^k ∧ p ≡ 1 [MOD k] := by
  have hk0 : k ≠ 0 := by omega
  let b := k
  have hgt : 1 < (eval (↑b) (cyclotomic k ℤ)).natAbs := by
    rcases le_iff_exists_add'.1 hk1.le with ⟨k, rfl⟩
    have hb : 2 ≤ b := hk1
    calc
      1 ≤ b - 1 := le_tsub_of_add_le_left hb
      _ < (eval (b : ℤ) (cyclotomic (k + 1) ℤ)).natAbs :=
        sub_one_lt_natAbs_cyclotomic_eval hk1 (succ_le_iff.1 hb).ne'
  let p := minFac (eval (↑b) (cyclotomic k ℤ)).natAbs
  have hprime : Fact p.Prime := ⟨minFac_prime hgt.ne'⟩
  have hroot : IsRoot (cyclotomic k (ZMod p)) (castRingHom (ZMod p) b) := by
    have : ((b : ℤ) : ZMod p) = ↑(Int.castRingHom (ZMod p) b) := by simp
    rw [IsRoot.def, ← map_cyclotomic_int k (ZMod p), eval_map, coe_castRingHom,
      ← Int.cast_natCast, this, eval₂_hom, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    apply Int.dvd_natAbs.1
    exact mod_cast minFac_dvd (eval (↑b) (cyclotomic k ℤ)).natAbs
  have hpb : ¬p ∣ b :=
    hprime.1.coprime_iff_not_dvd.1 (coprime_of_root_cyclotomic hk0.bot_lt hroot).symm
  have hdiv : orderOf (b : ZMod p) ∣ p - 1 :=
    ZMod.orderOf_dvd_card_sub_one (mt (CharP.cast_eq_zero_iff _ _ _).1 hpb)
  have : NeZero (k : ZMod p) :=
    NeZero.of_not_dvd (ZMod p) (show ¬ p ∣ k from hpb)
  have ho : k = orderOf (b : ZMod p) := (isRoot_cyclotomic_iff.mp hroot).eq_orderOf
  rw [← ho] at hdiv
  have hp2 := hprime.1.one_lt
  have hmin := Nat.le_of_dvd (show 0 < p-1 by omega) hdiv
  refine ⟨p, hprime.1, by omega, ?_, ((Nat.modEq_iff_dvd' hprime.1.pos).2 hdiv).symm⟩
  have he : (b : ZMod p)^k = 1 := by
    exact (congrArg (fun n : ℕ => (b : ZMod p)^n) ho).trans (pow_orderOf_eq_one _)
  have hm : b^k ≡ 1 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]
    exact he
  have hpow : 1 < b^k := one_lt_pow₀ (show 1 < b from hk1) hk0
  have hu := Nat.le_of_dvd (show 0 < b^k - 1 by omega) hm.symm.dvd'
  change p < b^k
  omega


def modulus (D : ℕ) : ℕ := 2 * Nat.lcmUpto D

theorem factor_dvd (d : ℕ) : M d ∣ d := by
  let s := d.primeFactors.filter (fun p => p ≠ 2)
  change max 1 (s.sup id) ∣ d
  by_cases hs : s.Nonempty
  · obtain ⟨p,hp,e⟩ := Finset.exists_mem_eq_sup s hs id
    obtain ⟨hpri,hd,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hp).1
    rw [e, id_eq, max_eq_right hpri.one_lt.le]
    exact hd
  · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
    simp

theorem odd_bound {d q : ℕ} (hp : q.Prime) (hd : q ∣ d) (hd0 : 0 < d)
    (hne : q ≠ 2) : q ≤ M d := by
  unfold M
  apply le_trans _ (le_max_right _ _)
  exact Finset.le_sup (f:=id) (Finset.mem_filter.mpr ⟨hp.mem_primeFactors hd hd0.ne',hne⟩)

/-- The only possible small-y obstruction has x = P-2 and M(x-y) dividing 3. -/
theorem twin {D P x y : ℕ} (hD : 18 ≤ D)
    (prog : P ≡ 1 [MOD modulus D]) (lt : y<x) (xp : x<P)
    (eq : x+y=P+M (x-y)) (hx : x.Prime) (_far : D<x-y) (small : y≤D) :
    P = x+2 ∧ M (x-y) ∣ 3 := by
  have gp : ∀ a : ℕ, 0 < a → a ≤ D → a ∣ P-1 := by
    intro a ha hle
    exact (dvd_mul_of_dvd_right (small_dvd ha hle) 2).trans prog.symm.dvd'
  have hm : 1 ≤ M (x-y) := le_max_left _ _
  let u := y - M (x-y) - 1
  have hu : P-1 = x + u := by unfold u; omega
  have pos : 0 < u := by
    by_contra! h
    have e : P-1 = x := by omega
    have dd := gp 2 (by decide) (by omega)
    rw [e] at dd
    rcases (Nat.dvd_prime hx).mp dd with h|h <;> omega
  have du := gp u pos (by unfold u; omega)
  rw [hu] at du
  have ux : u ∣ x := (Nat.dvd_add_left (dvd_refl u)).mp du
  have u1 : u = 1 := ((Nat.dvd_prime hx).mp ux).resolve_right (by unfold u; omega)
  have he : P-1 = (x-y)+M (x-y)+3 := by unfold u at u1; omega
  have dv := gp (M (x-y)) hm (by omega)
  rw [he] at dv
  exact ⟨by omega,(Nat.dvd_add_right (dvd_add (factor_dvd _) (dvd_refl _))).mp dv⟩

set_option maxHeartbeats 900000 in
theorem simultaneous (D P : ℕ) (hD : 18 ≤ D) (hP : P.Prime)
    (h : P ≡ 1 [MOD modulus D]) :
    ∀ x y : ℕ, y<x → x<P → x+y=P+M (x-y) → x.Prime → D<x-y ∧ D<y := by
  intro x y lt xp eq hx
  have far := obstruction D P hP.one_lt h lt eq hx
  refine ⟨far,?_⟩
  by_contra! small
  obtain ⟨he,h3⟩ := twin hD h lt xp eq hx far small
  let d := x-y
  let k := M d + 3
  have md : M d ≤ 3 := Nat.le_of_dvd (by decide : 0 < 3) h3
  have kb : 0 < k ∧ k ≤ 6 := by unfold k; omega
  have db : D < d := far
  have form : P-1=d+k := by unfold k d; omega
  let g := Nat.gcd d k
  have gd : g ∣ d := Nat.gcd_dvd_left d k
  have gk : g ∣ k := Nat.gcd_dvd_right d k
  have gb := Nat.le_of_dvd kb.1 gk
  have gp : 0 < g := Nat.gcd_pos_of_pos_left k (by omega)
  obtain ⟨t,ht⟩ := gd
  obtain ⟨p,hp,pt⟩ := Nat.exists_prime_and_dvd (n:=t) (by rintro rfl; simp at ht; omega)
  have gpd : g*p ∣ d := by rw [ht]; exact Nat.mul_dvd_mul_left g pt
  have pd : p ∣ d := (dvd_mul_left p g).trans gpd
  have pb : p ≤ 3 := by
    by_cases pe : p=2
    · omega
    exact (odd_bound hp pd (by omega) pe).trans md
  have gpD : g*p ≤ D :=
    (Nat.mul_le_mul (show g ≤ 6 by omega) pb).trans hD
  have dvd : g*p ∣ modulus D := dvd_mul_of_dvd_right (small_dvd (Nat.mul_pos gp hp.pos) gpD) _
  have all := dvd.trans h.symm.dvd'
  rw [form] at all
  have gpk : g*p ∣ k := (Nat.dvd_add_right gpd).mp all
  have gl : g*p ≤ g := Nat.le_of_dvd gp (Nat.dvd_gcd gpd gpk)
  exact (Nat.mul_lt_mul_of_pos_left hp.one_lt gp).not_ge (by simpa using gl)

end ShortEscape

/-! A337121. Elementary simultaneous escape at any constant larger than 1.
The only asymptotic input is a harmonic sum bound. -/
namespace SharpEscape
open OMA.S_oeis_a337121 Finset ShortEscape
open ArithmeticFunction hiding log id

theorem hyperbola (n K : ℕ) :
    (∑ j ∈ Icc 1 K, Chebyshev.psi ((n/j : ℕ) : ℝ)) ≤ n * Real.log n := by
  let S : Finset (Σ _ : ℕ, ℕ) := (Icc 1 K).sigma (fun j => Ioc 0 (n/j))
  let T : Finset (Σ _ : ℕ, ℕ) := (Icc 1 n).sigma (fun m => m.divisors)
  let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun z => ⟨z.2*z.1,z.2⟩
  have inj : Set.InjOn f (↑S : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨j,d⟩ h ⟨k,e⟩ _ ee
    have dp : 0 < d := (mem_Ioc.mp (mem_sigma.mp h).2).1
    have dd : d=e := congrArg (fun z => z.2) ee
    subst e
    have hh : d*j=d*k := congrArg (fun z => z.1) ee
    rw [Nat.eq_of_mul_eq_mul_left dp hh]
  have sub : S.image f ⊆ T := by
    intro z hz
    obtain ⟨⟨j,d⟩,h,rfl⟩ := mem_image.mp hz
    have jp : 0 < j := (mem_Icc.mp (mem_sigma.mp h).1).1
    have dp : 0 < d := (mem_Ioc.mp (mem_sigma.mp h).2).1
    have up : d*j ≤ n := (Nat.le_div_iff_mul_le jp).mp (mem_Ioc.mp (mem_sigma.mp h).2).2
    have pos := Nat.mul_pos dp jp
    exact mem_sigma.mpr ⟨mem_Icc.mpr ⟨pos,up⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right d j,pos.ne'⟩⟩
  calc
    _ = ∑ z ∈ S.image f, Λ z.2 := by
      rw [sum_image inj]
      unfold S
      rw [sum_sigma]
      simp only [Chebyshev.psi,Nat.floor_natCast,f]
    _ ≤ ∑ z ∈ T, Λ z.2 :=
      sum_le_sum_of_subset_of_nonneg sub (by intro i _ _; simp)
    _ = ∑ m ∈ Icc 1 n, Real.log m := by
      unfold T
      rw [sum_sigma]
      simp only [vonMangoldt_sum]
    _ ≤ ∑ _m ∈ Icc 1 n, Real.log n := by
      apply sum_le_sum
      intro m hm
      obtain ⟨lo,hi⟩ := mem_Icc.mp hm
      exact Real.log_le_log (by exact_mod_cast (show 0 < m from lo))
        (by exact_mod_cast hi)
    _ = _ := by simp

theorem small_lcm (c : ℝ) (hc : 1 < c) (T : ℕ) :
    ∃ n : ℕ, T ≤ n ∧ Real.log (Nat.lcmUpto n : ℝ) ≤ c*n := by
  by_contra! h
  let B := T+1
  have bp : 0 < B := by unfold B; omega
  have br : 0 < (B : ℝ) := by exact_mod_cast bp
  have cp : 0 < c := by linarith
  obtain ⟨K,hK⟩ := exists_nat_gt (Real.exp ((Real.log B + c)/(c-1)))
  have kr : 0 < (K:ℝ) := (Real.exp_pos _).trans hK
  have kp : 0 < K := by exact_mod_cast kr
  have key := (div_lt_iff₀ (by linarith : 0 < c-1)).mp ((Real.lt_log_iff_exp_lt kr).mpr hK)
  let n := B*K
  have np := Nat.mul_pos bp kp
  have nr : 0 < (n : ℝ) := by exact_mod_cast np
  have hn : (K:ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.le_mul_of_pos_left K bp
  have low : (∑ j ∈ Icc 1 K, c*(n:ℝ)*(j:ℝ)⁻¹) ≤
      ∑ j ∈ Icc 1 K, (Chebyshev.psi ((n/j:ℕ):ℝ) + c) := by
    apply sum_le_sum
    intro j hj
    obtain ⟨jp,jk⟩ := mem_Icc.mp hj
    have jp' : (0:ℝ)<j := by exact_mod_cast (show 0<j from jp)
    have hT : T ≤ n/j :=
      (Nat.le_div_iff_mul_le jp).mpr (Nat.mul_le_mul (Nat.le_succ T) jk)
    have hq : (n:ℝ)/j < ((n/j:ℕ):ℝ)+1 := by
      apply (div_lt_iff₀ jp').mpr
      exact_mod_cast ((Nat.div_lt_iff_lt_mul jp).mp (Nat.lt_succ_self (n/j)))
    rw [Chebyshev.psi_eq_log_lcmUpto, mul_assoc, ← div_eq_mul_inv]
    linarith [h _ hT, mul_lt_mul_of_pos_left hq cp]
  rw [← mul_sum, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
    nsmul_eq_mul] at low
  have harm : Real.log K ≤ ∑ j ∈ Icc 1 K, (j:ℝ)⁻¹ := by
    have h' := log_add_one_le_harmonic K
    rw [harmonic_eq_sum_Icc,Rat.cast_sum] at h'
    simp only [Rat.cast_inv,Rat.cast_natCast] at h'
    exact (Real.log_le_log kr (by norm_cast; omega : (K:ℝ) ≤ ↑(K+1:ℕ))).trans h'
  have lhs := (mul_le_mul_of_nonneg_left harm (mul_pos cp nr).le).trans low
  have lr := lhs.trans (add_le_add (hyperbola n K) (mul_le_mul_of_nonneg_right hn cp.le))
  have ln : Real.log n = Real.log B + Real.log K := by
    rw [show (n:ℝ)=(B:ℝ)*K by exact_mod_cast (rfl : n=B*K),Real.log_mul br.ne' kr.ne']
  rw [ln] at lr
  linarith [mul_lt_mul_of_pos_left key nr]



/-- The gap estimate uses both translates of half the even part of P-1.
The second translate can only be used when the smaller summand is prime. -/
theorem translates {D P x y : ℕ} (hD : 18 ≤ D) (pr : P.Prime)
    (prog : P ≡ 1 [MOD modulus D]) (lt : y < x) (xp : x < P)
    (eq : x+y=P+M (x-y)) (hx : x.Prime) :
    D < y ∧ 4*D < 3*(x-y) ∧ (y.Prime → 2*D+2 < x-y) := by
  obtain ⟨far,high⟩ := simultaneous D P hD pr prog x y lt xp eq hx
  let A := (P-1)/2
  let L := Nat.lcmUpto D
  obtain ⟨j,hj⟩ := prog.symm.dvd'
  change P-1=2*L*j at hj
  rw [Nat.mul_assoc] at hj
  have p1 := pr.one_lt
  have form : P=1+2*A := by unfold A; omega
  have divA : L ∣ A := ⟨j,by omega⟩
  have large : 2*D ≤ A := by
    have dA : D ∣ A := (small_dvd (by omega) le_rfl).trans divA
    by_contra! h
    have same := Nat.eq_of_dvd_of_lt_two_mul (by omega) dA h
    have d : D-1 ∣ A := (small_dvd (by omega) (by omega)).trans divA
    rw [same] at d
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) d (by omega)
    omega
  have hm := (factor_bounds (d:=x-y) (by omega)).1
  have half : 2*M (x-y) ≤ x-y := by
    by_contra! h
    have := Nat.eq_of_dvd_of_lt_two_mul (by omega) (factor_dvd (x-y)) h
    omega
  refine ⟨high,?_,?_⟩
  · by_contra! small
    let u := x-A
    have hu : 2*u=1+(x-y)+M (x-y) := by unfold u; omega
    have du : u ∣ A := (small_dvd (by omega) (by omega)).trans divA
    have dx : u ∣ x := by
      rw [show x=A+u by unfold u; omega]
      exact dvd_add du (dvd_refl _)
    rcases (Nat.dvd_prime hx).mp dx with e|e <;> omega
  · intro hy
    by_contra! small
    let v := A-y
    have hv : 2*v+1+M (x-y)=x-y := by unfold v; omega
    have dv : v ∣ A := (small_dvd (by omega) (by omega)).trans divA
    have dy : v ∣ y := by
      rw [show A=v+y by unfold v; omega] at dv
      exact (Nat.dvd_add_right (dvd_refl _)).mp dv
    rcases (Nat.dvd_prime hy).mp dy with e|e <;> omega

/-- For every real C>1 the elementary construction forces both coordinates
past log(log(P))/C on an unbounded sequence of primes. -/
theorem two_bounds (C : ℝ) (hc : 1 < C) (T : ℕ) :
    ∃ P : ℕ, P.Prime ∧ T < P ∧ ∀ x y : ℕ, y < x → x < P →
      x+y = P+M (x-y) → x.Prime →
      let t := Real.log (Real.log (P : ℝ))
      t < C * y ∧ 4*t < 3*C*((x-y : ℕ) : ℝ) ∧
        (y.Prime → 2*t < C*((x-y : ℕ) : ℝ)) := by
  let c := (C+1)/2
  have hc1 : 1 < c := by unfold c; linarith
  have hg : 0 < C-c := by unfold c; linarith
  let R := (2*c+2)/(C-c)
  have hr : 0<R := div_pos (by linarith) hg
  have heq : R*(C-c) = 2*c+2 := div_mul_cancel₀ _ hg.ne'
  obtain ⟨N,hN⟩ := exists_nat_gt (2*R/(C-c))
  obtain ⟨D,hD,hL⟩ := small_lcm c hc1 (N+T+18)
  have hd : 18 ≤ D := by omega
  have dn : (N:ℝ) ≤ D := by exact_mod_cast (show N ≤ D by omega)
  have d1 : 1 ≤ (D:ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
  have dR := (div_lt_iff₀ hg).mp (hN.trans_le dn)
  have hdv : D ∣ Nat.lcmUpto D := by
    unfold Nat.lcmUpto
    exact Finset.dvd_lcm (f:=id) (b:=D) (mem_Icc.mpr ⟨by omega,le_rfl⟩)
  have hbig : D ≤ modulus D := Nat.le_of_dvd (Nat.mul_pos (by decide) (Nat.lcmUpto_pos D))
    (dvd_mul_of_dvd_right hdv _)
  obtain ⟨P,hP,hlo,hhi,hprog⟩ := cyclotomic_bound (modulus D) (by omega)
  have hK : 1 < (modulus D : ℝ) := by exact_mod_cast (show 1 < modulus D by omega)
  have hKp : 0 < (modulus D : ℝ) := by linarith
  have hlog := Real.log_pos hK
  have hP1 : 1 < (P : ℝ) := by exact_mod_cast hP.one_lt
  have hpow : (P : ℝ) < (modulus D : ℝ) ^ modulus D := by exact_mod_cast hhi
  have hlogP := Real.log_lt_log (show (0:ℝ) < P by linarith) hpow
  rw [Real.log_pow] at hlogP
  have hll := Real.log_lt_log (Real.log_pos hP1) hlogP
  rw [Real.log_mul hKp.ne' hlog.ne'] at hll
  have hpos : (Nat.lcmUpto D : ℝ) ≠ 0 := by exact_mod_cast Nat.lcmUpto_ne_zero D
  have hKlog : Real.log (modulus D : ℝ) ≤ 1+c*D := by
    unfold modulus
    rw [Nat.cast_mul, Nat.cast_ofNat, Real.log_mul (by norm_num) hpos]
    linarith [Real.log_two_lt_d9]
  have hq := Real.log_le_sub_one_of_pos (div_pos hlog hr)
  rw [Real.log_div hlog.ne' hr.ne'] at hq
  have hdv' : Real.log (modulus D : ℝ)/R ≤ (C-c)*D/2 := by
    apply (div_le_iff₀ hr).mpr
    rw [show (C-c)*(D:ℝ)/2*R = (R*(C-c))*D/2 by ring, heq]
    linarith
  have lim : Real.log (Real.log (P:ℝ)) < C*D := by
    linarith [Real.log_le_sub_one_of_pos hr]
  refine ⟨P,hP,by omega,?_⟩
  intro x y hy hx he hp
  have cp : 0 < C := by linarith
  obtain ⟨high,gap,gap2⟩ := translates hd hP hprog hy hx he hp
  have a : (D : ℝ) < y := by exact_mod_cast high
  have b : 4*(D:ℝ) < 3*((x-y:ℕ):ℝ) := by exact_mod_cast gap
  refine ⟨lim.trans (mul_lt_mul_of_pos_left a cp),?_,?_⟩
  · linarith [mul_lt_mul_of_pos_left b cp]
  · intro hpy
    have h : 2*(D : ℝ) < ((x-y:ℕ):ℝ) := by
      exact_mod_cast (show 2*D < x-y by have := gap2 hpy; omega)
    linarith [mul_lt_mul_of_pos_left h cp]

end SharpEscape
#print axioms SharpEscape.hyperbola
#print axioms SharpEscape.small_lcm
#print axioms SharpEscape.translates
#print axioms SharpEscape.two_bounds
end

section


/-! A337121. Finite implication of the two-sided covering argument.
The existence of a suitable covering and the counting of primes in its
arithmetic progression use Ford--Maynard--Tao outside this file. -/
namespace CoveredShift
open OMA.S_oeis_a337121

/-- At every distance from 1 to H in either direction there is an odd
prime divisor at most U. The two divisors need not agree. -/
def Cover (P H U : ℕ) : Prop :=
  ∀ h : ℕ, 0 < h → h ≤ H →
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≤ U ∧ q ∣ P+h) ∧
    (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≤ U ∧ q ∣ P-h)

theorem exclusion {P H U x y : ℕ} (size : 2*U < P) (h : Cover P H U)
    (lt : y < x) (xp : x < P) (hx : x.Prime) (eq : x+y=P+M (x-y)) :
    H < 2*(x-y) ∧ H < y := by
  let d := x-y
  have hd : 0 < d := by unfold d; omega
  have hf : 1 ≤ M d := le_max_left _ _
  have hb : M d ≤ d := by
    refine max_le hd ?_
    apply Finset.sup_le
    intro q hq
    exact Nat.le_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  change x+y=P+M d at eq
  have large : U < x := by omega
  constructor
  · by_contra! hsmall
    change 2*d ≤ H at hsmall
    obtain ⟨q,hq,h2,hU,hdvd⟩ := (h (d+M d) (by omega) (by omega)).1
    rw [show P+(d+M d)=2*x by dsimp only [d] at *; omega] at hdvd
    have nd : ¬ q ∣ 2 := fun e => h2 ((Nat.dvd_prime Nat.prime_two).mp e |>.resolve_left hq.ne_one)
    have dq := (hq.dvd_mul.mp hdvd).resolve_left nd
    exact (hU.trans_lt large).ne (((Nat.dvd_prime hx).mp dq).resolve_left hq.ne_one)
  · by_contra! hsmall
    obtain ⟨q,hq,_,hU,dq⟩ := (h (P-x) (by omega) (by omega)).2
    rw [show P-(P-x)=x by omega] at dq
    exact (hU.trans_lt large).ne (((Nat.dvd_prime hx).mp dq).resolve_left hq.ne_one)

/-- A finite certificate can be reused for every sufficiently large P in
the same residue class. -/
theorem progression {Q a H U P : ℕ} (hp : P ≡ a [MOD Q])
    (cert : ∀ i : ℕ, 0 < i → i ≤ H →
      (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≤ U ∧ q ∣ Q ∧ q ∣ a+i) ∧
      (∃ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q ≤ U ∧ q ∣ Q ∧ a ≡ i [MOD q])) :
    Cover P H U := by
  intro i hi hle
  obtain ⟨⟨q,hq,h2,hu,hQ,hd⟩,⟨r,hr,h2',hu',hQ',hd'⟩⟩ := cert i hi hle
  constructor
  · refine ⟨q,hq,h2,hu,Nat.modEq_zero_iff_dvd.mp ?_⟩
    exact ((hp.of_dvd hQ).add_right i).trans (Nat.modEq_zero_iff_dvd.mpr hd)
  · refine ⟨r,hr,h2',hu',?_⟩
    exact ((hp.of_dvd hQ').trans hd').symm.dvd'

end CoveredShift
#print axioms CoveredShift.exclusion
#print axioms CoveredShift.progression
end

section



/- A337121. Finite, algebraic part of the prime-family argument.
   No dependence on the original statement's main theorem. -/
namespace PrimeFamily
open OMA.S_oeis_a337121

theorem maximal {k m : ℕ} (hk : 0 < k) (hkm : k < m)
    (hm : m.Prime) (ho : m ≠ 2) : M (k*m) = m := by
  unfold M
  apply le_antisymm
  · refine max_le hm.one_lt.le ?_
    apply Finset.sup_le
    intro q hq
    change q ≤ m
    obtain ⟨pq,dq,_⟩ := Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1
    rcases pq.dvd_mul.mp dq with h|h
    · exact (Nat.le_of_dvd hk h).trans hkm.le
    · exact Nat.le_of_dvd hm.pos h
  · apply le_trans _ (le_max_right _ _)
    exact Finset.le_sup (f:=id) (Finset.mem_filter.mpr
      ⟨hm.mem_primeFactors (dvd_mul_left m k) (Nat.mul_pos hk hm.pos).ne',ho⟩)

/-- The two coordinates of a parameter pair are the prime m and the smaller prime y.
    The gap multiplier k can vary between pairs. -/
def Good (p m y : ℕ) : Prop :=
  m.Prime ∧ m ≠ 2 ∧ m < y ∧ y.Prime ∧
  ∃ k : ℕ, 0 < k ∧ k < m ∧ 2*y+k*m = p+m ∧ (y+k*m).Prime

theorem pair {p m y : ℕ} (h : Good p m y) :
    let x := p+m-y
    x < p ∧ y < p ∧ x.Prime ∧ y.Prime ∧ x ≠ 2 ∧ y ≠ 2 ∧
    y < x ∧ y < x + M (x-y) ∧ x+y = p+M (x-y) := by
  rcases h with ⟨hm,ho,hmy,hy,k,hk,hkm,he,hx⟩
  have hd := Nat.mul_pos hk hm.pos
  have hm2 := hm.one_lt
  have hx' : p+m-y = y+k*m := by omega
  have hM : M (p+m-y-y) = m := by
    rw [show p+m-y-y = k*m by omega]
    exact maximal hk hkm hm ho
  dsimp only
  rw [hM]
  refine ⟨by omega,by omega,?_,hy,by omega,by omega,by omega,by omega,by omega⟩
  rw [hx']
  exact hx

theorem count_le (n : ℕ) (s : Finset (ℕ × ℕ))
    (h : ∀ z ∈ s, Good (pr n) z.1 z.2) : s.card ≤ a n := by
  unfold a
  apply Finset.card_le_card_of_injOn (fun z : ℕ × ℕ => (pr n+z.1-z.2,z.2))
  · intro z hz
    obtain ⟨hxp,hyp,hx,hy,hx2,hy2,hl,hr,he⟩ := pair (h z hz)
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hxp,Finset.mem_range.mpr hyp⟩,hx,hy,hx2,hy2,hl,hr,he⟩
  · rintro ⟨m,y⟩ ha ⟨m',y'⟩ hb he
    have hy := (pair (h (m,y) ha)).2.1
    have hy' := (pair (h (m',y') hb)).2.1
    simp only [Prod.mk.injEq] at he ⊢
    change y < pr n at hy
    change y' < pr n at hy'
    constructor <;> omega

/-- k = 2 gives the three linear forms t, p - 2t and 2p - 3t. -/
theorem three_primes (n t : ℕ)
    (lo : pr n < 3*t) (hi : 2*t+2 < pr n)
    (ht : t.Prime) (hm : (pr n-2*t).Prime) (hx : (2*pr n-3*t).Prime) :
    0 < a n := by
  have h : Good (pr n) (pr n-2*t) t := by
    refine ⟨hm,by omega,by omega,ht,2,by omega,by omega,by omega,?_⟩
    rw [show t+2*(pr n-2*t) = 2*pr n-3*t by omega]
    exact hx
  have hc := count_le n {(pr n-2*t,t)} (by simpa using h)
  rw [Finset.card_singleton] at hc
  omega

end PrimeFamily
#print axioms PrimeFamily.maximal
#print axioms PrimeFamily.pair
#print axioms PrimeFamily.count_le
#print axioms PrimeFamily.three_primes
end

section



/-!
A337121, short intervals. A finite cover for every input having a small
second summand. There are no primality assumptions on the three inputs.
The analytic estimates on smooth numbers are separate.
-/
namespace SmoothWindow
open OMA.S_oeis_a337121 Finset
open scoped Classical

def Smooth (Z n : ℕ) : Prop := ∀ q : ℕ, q.Prime → q ∣ n → q ≤ Z

noncomputable def candidates (J Z : ℕ) : Finset ℕ :=
  (Icc 1 J).filter (fun b => J ≤ b*Z ∧ Smooth Z b)

theorem extract_divisor {J Z d : ℕ} (hj : 0 < J) (hd : 0 < d)
    (hsize : J ≤ d*Z) (hs : Smooth Z d) :
    ∃ b ∈ candidates J Z, b ∣ d := by
  let S := (Icc 1 J).filter (fun b => b ∣ d)
  have sne : S.Nonempty :=
    ⟨1, mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl, hj⟩, one_dvd d⟩⟩
  let b := S.max' sne
  obtain ⟨hI,hb⟩ := mem_filter.mp (show b ∈ S from S.max'_mem sne)
  obtain ⟨bp,bJ⟩ := mem_Icc.mp hI
  refine ⟨b,mem_filter.mpr ⟨hI,?_,fun q hq hqb => hs q hq (hqb.trans hb)⟩,hb⟩
  by_contra! hsmall
  obtain ⟨v,hv⟩ := hb
  have vn : v ≠ 1 := by
    rintro rfl
    rw [mul_one] at hv
    exact hsmall.not_ge (hv ▸ hsize)
  obtain ⟨q,hq,hqv⟩ := Nat.exists_prime_and_dvd vn
  have bd : b*q ∣ d := by rw [hv]; exact Nat.mul_dvd_mul_left b hqv
  have hqZ := hs q hq ((dvd_mul_left q b).trans bd)
  have hlt : b < b*q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt bp
  have hle : b*q ≤ J := (Nat.mul_le_mul_left b hqZ).trans hsmall.le
  have hmem : b*q ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hle⟩,bd⟩
  exact hlt.not_ge (Finset.le_max' S _ hmem)

def block (X J Z b : ℕ) : Finset ℕ :=
  ((Icc 1 Z) ×ˢ (Icc ((X-2*Z)/b) ((X+J)/b))).image
    (fun z : ℕ × ℕ => b*z.2 + 2*z.1 - M (b*z.2))

theorem cover {X J Z p x y : ℕ} (hj : 0 < J) (hz : 2 ≤ Z)
    (hsize : J ≤ (X-2*Z)*Z) (hp : X ≤ p) (hP : p ≤ X+J)
    (hy : y ≤ Z) (hl : y < x) (hu : x < p) (he : x+y=p+M (x-y)) :
    p ∈ (candidates J Z).biUnion (block X J Z) := by
  let d := x-y
  have hm : 1 ≤ M d := le_max_left _ _
  have hf : d + 2*y = p+M d := by dsimp only [d]; omega
  have hmy : M d < y := by unfold d; omega
  have dl : X-2*Z ≤ d := by omega
  have du : d ≤ X+J := by omega
  have hd : 0 < d := by unfold d; omega
  have hs : Smooth Z d := by
    intro q hq hqd
    by_cases h : q = 2
    · omega
    have hqm : q ≤ M d := by
      unfold M
      apply le_trans _ (le_max_right _ _)
      exact Finset.le_sup (f:=id) (Finset.mem_filter.mpr
        ⟨hq.mem_primeFactors hqd hd.ne',h⟩)
    omega
  obtain ⟨b,hb,hbd⟩ := extract_divisor hj hd
    (hsize.trans (Nat.mul_le_mul_right Z dl)) hs
  have bp : 0 < b := (mem_Icc.mp (mem_filter.mp hb).1).1
  obtain ⟨k,hk⟩ := hbd
  have eq : d / b = k := by rw [hk,Nat.mul_div_cancel_left _ bp]
  have low : (X-2*Z)/b ≤ d/b := Nat.div_le_div_right dl
  have high : d/b ≤ (X+J)/b := Nat.div_le_div_right du
  rw [eq] at low high
  refine mem_biUnion.mpr ⟨b,hb,mem_image.mpr ⟨(y,k),mem_product.mpr
    ⟨mem_Icc.mpr ⟨by omega,hy⟩,mem_Icc.mpr ⟨low,high⟩⟩,?_⟩⟩
  change b*k+2*y-M (b*k)=p
  rw [← hk]
  omega

theorem finite_bound {X J Z : ℕ} (hj : 0 < J) (hz : 2 ≤ Z)
    (hsize : J ≤ (X-2*Z)*Z) (P : Finset ℕ)
    (h : ∀ p ∈ P, X ≤ p ∧ p ≤ X+J ∧
      ∃ x y : ℕ, y ≤ Z ∧ y < x ∧ x < p ∧ x+y=p+M (x-y)) :
    P.card ≤ ∑ b ∈ candidates J Z, Z * ((X+J)/b + 1 - (X-2*Z)/b) := by
  have sub : P ⊆ (candidates J Z).biUnion (block X J Z) := by
    intro p hp
    obtain ⟨l,u,x,y,hy,hl,hu,he⟩ := h p hp
    exact cover hj hz hsize l u hy hl hu he
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  apply sum_le_sum
  intro b _
  unfold block
  refine card_image_le.trans ?_
  rw [card_product,Nat.card_Icc,Nat.card_Icc]
  simp

#print axioms extract_divisor
#print axioms cover
#print axioms finite_bound
end SmoothWindow
end

section


/-! A337121. Finite counting in a fixed progression, including shifts
for which the shifted class is not invertible. No analytic estimates. -/
namespace SmoothProgression
open OMA.S_oeis_a337121 Finset SmoothWindow
open scoped Classical

private theorem scale_dvd {b d P : ℕ} (h : b ∣ d / d.gcd P) : d.gcd P*b ∣ d := by
  have he := Nat.mul_dvd_mul_left (d.gcd P) h
  rwa [Nat.mul_div_cancel' (Nat.gcd_dvd_left d P)] at he

theorem spacing {b d e P : ℕ} (hp : 0 < P) (h : d ≡ e [MOD P]) (lt : d < e)
    (hd : b ∣ d / d.gcd P) (he : b ∣ e / e.gcd P) : b*P ≤ e-d := by
  let g := d.gcd P
  have h1 : g*b ∣ d := scale_dvd hd
  have h2 : g*b ∣ e := by
    change d.gcd P*b ∣ e
    rw [h.gcd_eq]
    exact scale_dvd he
  have h3 := Nat.dvd_sub h2 h1
  have h4 : Nat.lcm (g*b) P ∣ e-d := Nat.lcm_dvd h3 h.dvd'
  have hg : (g*b).gcd P ∣ g :=
    Nat.dvd_gcd ((Nat.gcd_dvd_left _ _).trans h1) (Nat.gcd_dvd_right _ _)
  have gp : 0 < g := Nat.gcd_pos_of_pos_right _ hp
  apply Nat.le_of_mul_le_mul_left _ gp
  calc
    g*(b*P) = (g*b).gcd P * (g*b).lcm P := by rw [Nat.gcd_mul_lcm,Nat.mul_assoc]
    _ ≤ g*(e-d) := Nat.mul_le_mul (Nat.le_of_dvd gp hg) (Nat.le_of_dvd (by omega) h4)

noncomputable def slice (X P a h b : ℕ) : Finset ℕ :=
  (Icc h X).filter (fun p => p ≡ a [MOD P] ∧ b ∣ (p-h) / (p-h).gcd P)

theorem slice_bound {X P a h b : ℕ} (hp : 0 < P) (hb : 0 < b) :
    (slice X P a h b).card ≤ X/(b*P)+1 := by
  let L := b*P
  have hl : 0 < L := Nat.mul_pos hb hp
  have strict : ∀ p ∈ slice X P a h b, ∀ q ∈ slice X P a h b, p<q → p/L<q/L := by
    intro p pp q qq pq
    obtain ⟨ph,hpa,pd⟩ := mem_filter.mp pp
    obtain ⟨qh,hqa,qd⟩ := mem_filter.mp qq
    have hlp := (mem_Icc.mp ph).1
    have hlq := (mem_Icc.mp qh).1
    have e : p-h ≡ q-h [MOD P] := (hpa.trans hqa.symm).sub_right hlp hlq
    have sep : L ≤ (q-h)-(p-h) := spacing hp e (by omega) pd qd
    apply (Nat.le_div_iff_mul_le hl).mpr
    rw [Nat.succ_mul]
    have := Nat.div_mul_le_self p L
    omega
  rw [← card_range (X/(b*P)+1)]
  apply card_le_card_of_injOn (fun p : ℕ => p/L)
  · intro p pp
    exact mem_range.mpr (Nat.lt_succ_of_le
      (Nat.div_le_div_right (mem_Icc.mp (mem_filter.mp pp).1).2))
  · intro p pp q qq he
    rcases lt_trichotomy p q with l|e|g
    · exact ((strict p pp q qq l).ne he).elim
    · exact e
    · exact ((strict q qq p pp g).ne he.symm).elim

theorem cover {X P a J Z p x y : ℕ} (hp : 0 < P) (hj : 0 < J) (hz : 2 ≤ Z)
    (low : J*P+2*Z ≤ p) (high : p ≤ X) (prog : p ≡ a [MOD P])
    (hy : y ≤ Z) (hl : y < x) (hu : x < p) (he : x+y=p+M (x-y)) :
    p ∈ (candidates J Z).biUnion (fun b => (Icc 1 (2*Z)).biUnion (fun h => slice X P a h b)) := by
  let d := x-y
  let h := p-d
  let g := d.gcd P
  have hm : 1 ≤ M d := le_max_left _ _
  have md : M d < y := by unfold d; omega
  have hd : 0 < d := by unfold d; omega
  have hi : h ∈ Icc 1 (2*Z) := mem_Icc.mpr (by unfold h d; omega)
  have eq : p-h=d := by unfold h d; omega
  have hgp : 0 < g := Nat.gcd_pos_of_pos_right d hp
  have hg : g ≤ P := Nat.le_of_dvd hp (Nat.gcd_dvd_right d P)
  have big : J ≤ d/g := by
    apply (Nat.le_div_iff_mul_le hgp).mpr
    refine (Nat.mul_le_mul_left J hg).trans ?_
    unfold d
    omega
  have hs : Smooth Z (d/g) := by
    intro q hq hqd
    by_cases h2 : q=2
    · omega
    have hdiv : q ∣ d := hqd.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))
    have hqm : q ≤ M d := by
      unfold M
      apply le_trans _ (le_max_right _ _)
      exact Finset.le_sup (f:=id) (Finset.mem_filter.mpr ⟨hq.mem_primeFactors hdiv hd.ne',h2⟩)
    omega
  obtain ⟨b,hb,hb'⟩ := extract_divisor hj (hj.trans_le big)
    (big.trans (Nat.le_mul_of_pos_right _ (by omega : 0<Z))) hs
  refine mem_biUnion.mpr ⟨b,hb,mem_biUnion.mpr ⟨h,hi,mem_filter.mpr
    ⟨mem_Icc.mpr ⟨Nat.sub_le _ _,high⟩,prog,?_⟩⟩⟩
  rw [eq]
  exact hb'

theorem finite_bound {X P a J Z : ℕ} (hp : 0 < P) (hj : 0 < J) (hz : 2 ≤ Z)
    (s : Finset ℕ) (h : ∀ p ∈ s, J*P+2*Z ≤ p ∧ p ≤ X ∧ p ≡ a [MOD P] ∧
      ∃ x y : ℕ, y ≤ Z ∧ y < x ∧ x < p ∧ x+y=p+M (x-y)) :
    s.card ≤ ∑ b ∈ candidates J Z, 2*Z * (X/(b*P)+1) := by
  have sub : s ⊆ (candidates J Z).biUnion
      (fun b => (Icc 1 (2*Z)).biUnion (fun j => slice X P a j b)) := by
    intro p pp
    obtain ⟨lo,hi,pr,x,y,hy,hl,hu,he⟩ := h p pp
    exact cover hp hj hz lo hi pr hy hl hu he
  refine ((card_le_card sub).trans card_biUnion_le).trans ?_
  apply sum_le_sum
  intro b hb
  have pos : 0 < b := (mem_Icc.mp (mem_filter.mp hb).1).1
  refine card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _j ∈ Icc 1 (2*Z), (X/(b*P)+1) := sum_le_sum fun _ _ => slice_bound hp pos
    _ = _ := by rw [sum_const,Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]

end SmoothProgression
#print axioms SmoothProgression.spacing
#print axioms SmoothProgression.slice_bound
#print axioms SmoothProgression.cover
#print axioms SmoothProgression.finite_bound
end

