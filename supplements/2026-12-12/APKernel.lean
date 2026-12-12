import SieveResults

namespace ProgressionSieve
open Finset Nat
open SmoothWindow (H hs Hpos)

def keep (P : Finset ℕ) (n : ℕ) := ∀ p ∈ P, ¬ p ∣ n
instance (P : Finset ℕ) (n : ℕ) : Decidable (keep P n) := by unfold keep; infer_instance

def sample (M R : ℕ) := (Icc 1 R).filter (fun n => n.Coprime M)
noncomputable def copMass (M R : ℕ) := ∑ n ∈ sample M R, (n:ℝ)⁻¹
noncomputable def mass (P : Finset ℕ) (R : ℕ) :=
  ∑ n ∈ Icc 1 R with keep P n, (n:ℝ)⁻¹

theorem step (P : Finset ℕ) (R p : ℕ) (pr : p.Prime) :
    (1-(p:ℝ)⁻¹)*mass P R ≤ mass (insert p P) R := by
  let S := (Icc 1 R).filter (keep P)
  let D := S.filter fun n => p ∣ n
  have eq : (Icc 1 R).filter (keep (insert p P)) = S \ D := by
    ext n
    simp [keep,S,D]
    tauto
  have div (n : ℕ) (hn : n ∈ D) := (mem_filter.mp hn).2
  have inj : Set.InjOn (fun n => n/p) (D:Set ℕ) := by
    intro x hx y hy e
    have h := Nat.div_mul_cancel (div x hx)
    change x/p=y/p at e
    rw [e,Nat.div_mul_cancel (div y hy)] at h
    exact h.symm
  have sub : D.image (fun n => n/p) ⊆ S := by
    intro u hu
    obtain ⟨n,hn,rfl⟩ := mem_image.mp hu
    obtain ⟨le,kp⟩ := mem_filter.mp (mem_filter.mp hn).1
    obtain ⟨np,nr⟩ := mem_Icc.mp le
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd np (div n hn)) pr.pos,
      (Nat.div_le_self _ _).trans nr⟩,?_⟩
    exact fun q hq dq => kp q hq (dq.trans (Nat.div_dvd_of_dvd (div n hn)))
  have low : (∑ n ∈ D, (n:ℝ)⁻¹) ≤ (p:ℝ)⁻¹*mass P R := by
    calc
      _ = (p:ℝ)⁻¹ * ∑ u ∈ D.image (fun n => n/p), (u:ℝ)⁻¹ := by
        rw [sum_image inj,mul_sum]
        apply sum_congr rfl
        intro n hn
        rw [← mul_inv,← Nat.cast_mul,Nat.mul_div_cancel' (div n hn)]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)) (by positivity)
  have diff : mass (insert p P) R = mass P R - ∑ n ∈ D, (n:ℝ)⁻¹ := by
    unfold mass
    rw [eq,sum_sdiff_eq_sub (show D ⊆ S from filter_subset _ _)]
  rw [diff]
  linarith

theorem product_lower (P : Finset ℕ) (R : ℕ) (pr : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, (1-(p:ℝ)⁻¹)) * H R ≤ mass P R := by
  induction P using Finset.induction_on with
  | empty => simp [mass,keep,hs]
  | @insert p P ne ih =>
    have pp := pr p (mem_insert_self _ _)
    have nn : 0 ≤ 1 - (p:ℝ)⁻¹ :=
      sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast pp.one_le))
    rw [prod_insert ne,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih fun i hi => pr i (mem_insert_of_mem hi)) nn).trans
      (step P R p pp)

theorem copMass_lower (M R : ℕ) (mp : 0 < M) :
    (M.totient:ℝ)/M * H R ≤ copMass M R := by
  have eq : sample M R = (Icc 1 R).filter (keep M.primeFactors) := by
    unfold sample
    apply filter_congr
    intro n _
    constructor
    · intro cp p hp pd
      obtain ⟨pp,pm,_⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,pp,pd,pm⟩ cp
    intro k
    by_contra no
    obtain ⟨p,pp,pd,pm⟩ := Nat.Prime.not_coprime_iff_dvd.mp no
    exact k p (Nat.mem_primeFactors.mpr ⟨pp,pm,mp.ne'⟩) pd
  have q := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors M)
  simp only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_inv,
    Rat.cast_one] at q
  rw [q,mul_div_cancel_left₀ _ (show (M:ℝ) ≠ 0 by positivity),copMass,eq]
  exact product_lower M.primeFactors R (fun p hp => (Nat.mem_primeFactors.mp hp).1)

theorem copMass_pos {M R : ℕ} (mp : 0 < M) (rp : 0 < R) : 0 < copMass M R := by
  have tp := Nat.totient_pos.mpr mp
  exact lt_of_lt_of_le (mul_pos (by positivity) (Hpos rp)) (copMass_lower M R mp)

end ProgressionSieve
#print axioms ProgressionSieve.copMass_lower


namespace ProgressionSieve
open Finset Nat
open UniqueFactorizationMonoid (radical radical_dvd_self squarefree_radical)

noncomputable def groupMass (M R t : ℕ) :=
  ∑ m ∈ sample M R with radical m=t, (m:ℝ)⁻¹

theorem sum_mass (M R : ℕ) : ∑ t ∈ Icc 1 R, groupMass M R t = copMass M R :=
  sum_fiberwise_of_maps_to (fun _ hm => IntervalSieve.rad_mem (mem_filter.mp hm).1) _

theorem mass_bound {M R t : ℕ} (ht : 0 < t) :
    (t.totient:ℝ)*groupMass M R t ≤ 1 := by
  apply le_trans _ (IntervalSieve.mass_bound (R:=R) ht)
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
  intro x hx
  obtain ⟨le,e⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨(mem_filter.mp le).1,e⟩

theorem quotient_mem {m d M R : ℕ} (hm : m ∈ sample M R) (pd : d ∣ m) :
    m/d ∈ sample M R := by
  obtain ⟨le,cp⟩ := mem_filter.mp hm
  obtain ⟨mp,mr⟩ := mem_Icc.mp le
  have dp := Nat.pos_of_dvd_of_pos pd mp
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd mp pd) dp,
    (Nat.div_le_self _ _).trans mr⟩,cp.of_dvd_left (Nat.div_dvd_of_dvd pd)⟩

end ProgressionSieve

namespace ProgressionSieve
open Finset Nat
open UniqueFactorizationMonoid (radical radical_dvd_self squarefree_radical)
open scoped ArithmeticFunction.Moebius
open ArithmeticFunction (moebius_sq_eq_one_of_squarefree abs_moebius_le_one)
open SmoothWindow (H hs)

/-- Dividing the actual sieve coefficients by d diagonalises their quadratic form. -/
noncomputable def w (M R d : ℕ) :=
  ∑ m ∈ sample M R with d ∣ radical m, (μ (radical m/d) : ℝ) * (μ (radical m):ℝ) * (m:ℝ)⁻¹

theorem normOne (M R : ℕ) : w M R 1 = copMass M R := by
  rw [w,copMass]
  simp only [one_dvd,filter_true,Nat.div_one]
  apply sum_congr rfl
  intro m _
  have sq : (μ (radical m) : ℝ)^2=1 := by exact_mod_cast
    (moebius_sq_eq_one_of_squarefree (squarefree_radical (a:=m)))
  rw [← pow_two,sq,one_mul]

private theorem orth (R t k : ℕ) (ht : 0 < t) (hk : k ∈ Icc 1 R) :
    ∑ d ∈ Icc 1 R with t ∣ d ∧ d ∣ k, (μ (k/d) : ℝ) =
      if k=t then 1 else 0 := by
  obtain ⟨kp,kr⟩ := mem_Icc.mp hk
  by_cases td : t ∣ k
  · have qp := Nat.div_pos (Nat.le_of_dvd kp td) ht
    have eq : k/t=1 ↔ k=t := by
      constructor
      · intro e
        simpa [e] using (Nat.div_mul_cancel td).symm
      rintro rfl
      exact Nat.div_self ht
    have z : ∑ d ∈ (k/t).divisors, (μ d : ℝ) = if k=t then 1 else 0 := by
      have h : ∑ d ∈ (k/t).divisors, μ d = if k=t then 1 else 0 := by
        rw [← ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.moebius_mul_coe_zeta,
          ArithmeticFunction.one_apply]
        simp only [eq]
      exact_mod_cast h
    rw [← z, ← Nat.sum_div_divisors (k/t) (fun d => (μ d : ℝ))]
    symm
    apply sum_bij (fun e _ => t*e)
    · intro e he
      have dv := Nat.mul_dvd_mul_left t (Nat.dvd_of_mem_divisors he)
      rw [Nat.mul_div_cancel' td] at dv
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos ht (Nat.pos_of_mem_divisors he),
        (Nat.le_of_dvd kp dv).trans kr⟩,dvd_mul_right _ _,dv⟩
    · exact fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left ht he
    · intro d hd
      obtain ⟨_,⟨e,rfl⟩,dvd⟩ := mem_filter.mp hd
      have z := (Nat.mul_dvd_mul_iff_left ht).mp (show t*e ∣ t*(k/t) by
        rw [Nat.mul_div_cancel' td];exact dvd)
      exact ⟨e,Nat.mem_divisors.mpr ⟨z,qp.ne'⟩,rfl⟩
    · intro e _
      rw [Nat.div_div_eq_div_mul]
  have no : k ≠ t := fun e => td (e ▸ dvd_refl t)
  rw [if_neg no]
  apply sum_eq_zero
  intro d hd
  exact False.elim (td ((mem_filter.mp hd).2.1.trans (mem_filter.mp hd).2.2))

theorem transform (M R t : ℕ) (ht : 0 < t) :
    ∑ d ∈ Icc 1 R with t ∣ d, w M R d = (μ t:ℝ) * groupMass M R t := by
  unfold w groupMass
  simp only [sum_filter,ite_sum_zero]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro m hm
  have h := orth R t (radical m) ht (IntervalSieve.rad_mem (mem_filter.mp hm).1)
  calc
    _ = (∑ d ∈ Icc 1 R with t ∣ d ∧ d ∣ radical m, (μ (radical m/d) : ℝ)) *
        (μ (radical m):ℝ) * (m:ℝ)⁻¹ := by
      rw [sum_mul,sum_mul,sum_filter]
      simp only [ite_and]
    _ = _ := by
      rw [h]
      by_cases e : radical m=t <;> simp [e]

theorem zero_weight (M R d : ℕ) (nc : ¬ d.Coprime M) : w M R d = 0 := by
  apply sum_eq_zero
  intro n hn
  obtain ⟨le,pd⟩ := mem_filter.mp hn
  exact False.elim (nc ((mem_filter.mp le).2.of_dvd_left (pd.trans radical_dvd_self)))

private theorem muAbs (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n:=d))

theorem smallWeights (M R d : ℕ) (hd : 0 < d) : |(d:ℝ) * w M R d| ≤ copMass M R := by
  let S := (sample M R).filter (fun m => d ∣ radical m)
  have pd (m : ℕ) (hm : m ∈ S) : d ∣ m := (mem_filter.mp hm).2.trans radical_dvd_self
  
  have inj : Set.InjOn (fun m => m/d) (S : Set ℕ) := by
    intro x hx y hy e
    have h := Nat.div_mul_cancel (pd x hx)
    change x/d=y/d at e
    rw [e,Nat.div_mul_cancel (pd y hy)] at h
    exact h.symm
  have sub : S.image (fun m => m/d) ⊆ sample M R := by
    intro u hu
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    exact quotient_mem (mem_filter.mp hm).1 (pd m hm)
  rw [w,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ m ∈ S, (↑(m/d : ℕ):ℝ)⁻¹ := by
      apply sum_le_sum
      intro m hm
      rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)⁻¹)]
      have eq : (m:ℝ)=(d:ℝ)*↑(m/d : ℕ) := by exact_mod_cast (Nat.mul_div_cancel' (pd m hm)).symm
      rw [eq]
      calc
        _ ≤ (d:ℝ) * (1*1*((d:ℝ)*↑(m/d : ℕ))⁻¹) := by
          gcongr <;> apply muAbs
        _ = _ := by
          rw [one_mul,one_mul,mul_inv,← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul]
    _ = ∑ u ∈ S.image (fun m => m/d), (u:ℝ)⁻¹ := by rw [sum_image inj]
    _ ≤ _ := by
      rw [copMass]
      exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

end ProgressionSieve
#print axioms ProgressionSieve.transform
#print axioms ProgressionSieve.smallWeights

namespace ProgressionSieve
open Finset Nat
open scoped ArithmeticFunction.Moebius
open ArithmeticFunction (abs_moebius_le_one)
open SmoothWindow (H hs)

/-- The quadratic-form main term, evaluated by expanding gcd as a totient divisor sum. -/
theorem mainTerm (M R : ℕ) :
    ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, (↑(d.gcd e):ℝ)*w M R d*w M R e ≤ copMass M R := by
  let S := Icc 1 R
  have gcd (d e : ℕ) (hd : d ∈ S) :
      (↑(d.gcd e):ℝ) = ∑ t ∈ S, if t ∣ d ∧ t ∣ e then (t.totient:ℝ) else 0 := by
    have dp : 0 < d := (mem_Icc.mp hd).1
    have gp := Nat.gcd_pos_of_pos_left e dp
    have same : S.filter (fun t => t ∣ d ∧ t ∣ e) = (d.gcd e).divisors := by
      ext t
      rw [mem_filter,← Nat.dvd_gcd_iff,Nat.mem_divisors]
      constructor
      · exact fun h => ⟨h.2,gp.ne'⟩
      intro h
      have td := h.1.trans (Nat.gcd_dvd_left d e)
      exact ⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos td dp,
        (Nat.le_of_dvd dp td).trans (mem_Icc.mp hd).2⟩,h.1⟩
    rw [← sum_filter,same,← Nat.cast_sum,Nat.sum_totient]
  calc
    _ = ∑ d ∈ S, ∑ e ∈ S, ∑ t ∈ S,
        if t ∣ d ∧ t ∣ e then (t.totient:ℝ)*w M R d*w M R e else 0 := by
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro e _
      rw [gcd d e hd,sum_mul,sum_mul]
      simp only [ite_mul,zero_mul]
    _ = ∑ t ∈ S, (t.totient:ℝ) * (∑ d ∈ S with t ∣ d, w M R d)^2 := by
      conv_lhs =>
        arg 2
        ext
        rw [sum_comm]
      rw [sum_comm]
      apply sum_congr rfl
      intro t _
      rw [pow_two,sum_mul,mul_sum,sum_filter]
      apply sum_congr rfl
      intro d _
      by_cases td : t ∣ d
      · simp only [td,true_and,mul_sum,sum_filter,mul_ite,mul_zero,mul_assoc,ite_true]
      simp [td]
    _ ≤ _ := by
      rw [← sum_mass M R]
      apply sum_le_sum
      intro t ht
      have tp : 0 < t := (mem_Icc.mp ht).1
      change (t.totient:ℝ) * (∑ d ∈ Icc 1 R with t ∣ d, w M R d)^2 ≤ _
      rw [transform M R t tp,mul_pow]
      have non : 0 ≤ groupMass M R t := sum_nonneg (fun _ _ => by positivity)
      have norm : (μ t:ℝ)^2 ≤ 1 := by
        have h : |(μ t:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=t))
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
      calc
        _ ≤ (t.totient:ℝ)*(1*groupMass M R t^2) := by gcongr
        _ = ((t.totient:ℝ)*groupMass M R t)*groupMass M R t := by ring
        _ ≤ _ := mul_le_of_le_one_left non (mass_bound tp)

end ProgressionSieve
#print axioms ProgressionSieve.mainTerm
