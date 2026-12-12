import Smooth
namespace IntervalSieve
open Finset Nat
open UniqueFactorizationMonoid (radical radical_dvd_self squarefree_radical)

noncomputable def groupMass (R t : ℕ) :=
  ∑ m ∈ Icc 1 R with radical m=t, (m:ℝ)⁻¹

theorem rad_mem {m R : ℕ} (hm : m ∈ Icc 1 R) : radical m ∈ Icc 1 R :=
  mem_Icc.mpr ⟨Nat.radical_pos m,
    (Nat.le_of_dvd (mem_Icc.mp hm).1 radical_dvd_self).trans (mem_Icc.mp hm).2⟩

theorem sum_mass (R : ℕ) : ∑ t ∈ Icc 1 R, groupMass R t = SmoothWindow.H R := by
  rw [SmoothWindow.hs]
  exact sum_fiberwise_of_maps_to (fun _ hm => rad_mem hm) _

private theorem scale {t R : ℕ} (ht : 0 < t) (u : ℕ) (hu : u ∣ t^R) :
    (u*t).totient = u*t.totient := by
  induction u using Nat.strong_induction_on with
  | h u ih =>
    have up := Nat.pos_of_dvd_of_pos hu (pow_pos ht R)
    by_cases h : u=1
    · simp [h]
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show u ≠ 1 from h)
    have pt := hp.dvd_of_dvd_pow (pd.trans hu)
    obtain ⟨z,rfl⟩ := pd
    have zp : 0 < z := Nat.pos_of_dvd_of_pos (dvd_mul_left _ _) up
    have lt : z < p*z := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt zp
    rw [mul_assoc, Nat.totient_mul_of_prime_of_dvd hp (pt.trans (dvd_mul_left _ _)),
      ih z lt ((dvd_mul_left _ _).trans hu),mul_assoc]

theorem mass_bound {R t : ℕ} (ht : 0 < t) :
    (t.totient:ℝ)*groupMass R t ≤ 1 := by
  let M := t^R
  let S := (Icc 1 R).filter (fun m => radical m=t)
  let f := fun m => M/m*t
  have pm : 0 < M := pow_pos ht R
  have pos (m : ℕ) (hm : m ∈ S) : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
  have dvd (m : ℕ) (hm : m ∈ S) : m ∣ M := by
    obtain ⟨hi,e⟩ := mem_filter.mp hm
    have d := Nat.dvd_radical_pow_self (pos m hm).ne'
    rw [e] at d
    exact d.trans (pow_dvd_pow t (mem_Icc.mp hi).2)
  have incl : S.image f ⊆ M.divisors := by
    intro x hx
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hx
    have td : t ∣ m := by rw [← (mem_filter.mp hm).2]; exact radical_dvd_self
    apply Nat.mem_divisors.mpr
    exact ⟨(Nat.mul_dvd_mul_left (M/m) td).trans (dvd_of_eq (Nat.div_mul_cancel (dvd m hm))),pm.ne'⟩
  have inj : Set.InjOn f (S : Set ℕ) := by
    intro a ha b hb eq
    have he : M/a=M/b := Nat.eq_of_mul_eq_mul_right ht eq
    have e := Nat.div_mul_cancel (dvd b hb)
    rw [← he] at e
    have hpos : 0 < M/a := Nat.div_pos (Nat.le_of_dvd pm (dvd a ha)) (pos a ha)
    exact Nat.eq_of_mul_eq_mul_left hpos ((Nat.div_mul_cancel (dvd a ha)).trans e.symm)
  have bound : ∑ m ∈ S, (f m).totient ≤ M := by
    calc
      _ = ∑ z ∈ S.image f, z.totient := (sum_image inj).symm
      _ ≤ ∑ z ∈ M.divisors, z.totient := sum_le_sum_of_subset_of_nonneg incl (fun _ _ _ => zero_le _)
      _ = M := Nat.sum_totient M
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<M by exact_mod_cast pm)
  rw [mul_one,groupMass,mul_sum,mul_sum]
  calc
    _ = ∑ m ∈ S, ((f m).totient:ℝ) := by
      apply sum_congr rfl
      intro m hm
      have h := Nat.div_mul_cancel (dvd m hm)
      have e : (↑(M/m : ℕ):ℝ)*m=M := by exact_mod_cast h
      have p := pos m hm
      unfold f
      rw [scale (R:=R) ht _ (Nat.div_dvd_of_dvd (dvd m hm)),Nat.cast_mul]
      conv_lhs => rw [← e]
      field_simp
      rfl
    _ ≤ (M:ℝ) := by exact_mod_cast bound

end IntervalSieve
#print axioms IntervalSieve.mass_bound


namespace IntervalSieve
open Finset Nat
open UniqueFactorizationMonoid (radical radical_dvd_self squarefree_radical)
open scoped ArithmeticFunction.Moebius
open ArithmeticFunction (moebius_sq_eq_one_of_squarefree abs_moebius_le_one)
open SmoothWindow (H hs)

/-- Dividing the actual sieve coefficients by d diagonalises their quadratic form. -/
noncomputable def w (R d : ℕ) :=
  ∑ m ∈ Icc 1 R with d ∣ radical m, (μ (radical m/d) : ℝ) * (μ (radical m):ℝ) * (m:ℝ)⁻¹

theorem normOne (R : ℕ) : w R 1 = H R := by
  rw [w,hs]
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

theorem transform (R t : ℕ) (ht : 0 < t) :
    ∑ d ∈ Icc 1 R with t ∣ d, w R d = (μ t:ℝ) * groupMass R t := by
  unfold w groupMass
  simp only [sum_filter,ite_sum_zero]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro m hm
  have h := orth R t (radical m) ht (rad_mem hm)
  calc
    _ = (∑ d ∈ Icc 1 R with t ∣ d ∧ d ∣ radical m, (μ (radical m/d) : ℝ)) *
        (μ (radical m):ℝ) * (m:ℝ)⁻¹ := by
      rw [sum_mul,sum_mul,sum_filter]
      simp only [ite_and]
    _ = _ := by
      rw [h]
      by_cases e : radical m=t <;> simp [e]

private theorem muAbs (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n:=d))

theorem smallWeights (R d : ℕ) (hd : 0 < d) : |(d:ℝ) * w R d| ≤ H R := by
  let S := (Icc 1 R).filter (fun m => d ∣ radical m)
  have pd (m : ℕ) (hm : m ∈ S) : d ∣ m := (mem_filter.mp hm).2.trans radical_dvd_self
  have pos (m : ℕ) (hm : m ∈ S) : 0 < m := (mem_Icc.mp (mem_filter.mp hm).1).1
  have inj : Set.InjOn (fun m => m/d) (S : Set ℕ) := by
    intro x hx y hy e
    have h := Nat.div_mul_cancel (pd x hx)
    change x/d=y/d at e
    rw [e,Nat.div_mul_cancel (pd y hy)] at h
    exact h.symm
  have sub : S.image (fun m => m/d) ⊆ Icc 1 R := by
    intro u hu
    obtain ⟨m,hm,rfl⟩ := mem_image.mp hu
    exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (pos m hm) (pd m hm)) hd,
      (Nat.div_le_self _ _).trans (mem_Icc.mp (mem_filter.mp hm).1).2⟩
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
      rw [hs]
      exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity)

end IntervalSieve
#print axioms IntervalSieve.transform
#print axioms IntervalSieve.smallWeights

namespace IntervalSieve
open Finset Nat
open scoped ArithmeticFunction.Moebius
open ArithmeticFunction (abs_moebius_le_one)
open SmoothWindow (H hs)

/-- The quadratic-form main term, evaluated by expanding gcd as a totient divisor sum. -/
theorem mainTerm (R : ℕ) :
    ∑ d ∈ Icc 1 R, ∑ e ∈ Icc 1 R, (↑(d.gcd e):ℝ)*w R d*w R e ≤ H R := by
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
        if t ∣ d ∧ t ∣ e then (t.totient:ℝ)*w R d*w R e else 0 := by
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro e _
      rw [gcd d e hd,sum_mul,sum_mul]
      simp only [ite_mul,zero_mul]
    _ = ∑ t ∈ S, (t.totient:ℝ) * (∑ d ∈ S with t ∣ d, w R d)^2 := by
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
      rw [← sum_mass]
      apply sum_le_sum
      intro t ht
      have tp : 0 < t := (mem_Icc.mp ht).1
      change (t.totient:ℝ) * (∑ d ∈ Icc 1 R with t ∣ d, w R d)^2 ≤ _
      rw [transform R t tp,mul_pow]
      have non : 0 ≤ groupMass R t := sum_nonneg (fun _ _ => by positivity)
      have norm : (μ t:ℝ)^2 ≤ 1 := by
        have h : |(μ t:ℝ)| ≤ 1 := by exact_mod_cast (abs_moebius_le_one (n:=t))
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
      calc
        _ ≤ (t.totient:ℝ)*(1*groupMass R t^2) := by gcongr
        _ = ((t.totient:ℝ)*groupMass R t)*groupMass R t := by ring
        _ ≤ _ := mul_le_of_le_one_left non (mass_bound tp)

end IntervalSieve
#print axioms IntervalSieve.mainTerm
