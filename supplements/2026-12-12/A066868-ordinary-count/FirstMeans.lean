import PrimeMeans

/-!
The centered residue indicators, covariance expansion and the pointwise
first-success comparison are adapted from Deldor14’s PrimeVariance and
PrimeSuccess (archive b91a7fd2e59f55849e16c3df999a90493bf31641).
Here every average is an ordinary partial sum divided by its endpoint.
-/

namespace OrdinaryPrimeCounts
open Filter Topology Finset SafeDensity SafeWindows OMA.S_oeis_a066868
open scoped Classical
private theorem cr (d p : ℕ) (h : p.Prime ∧ d < p) (dp : 0 < d) :
    d.Coprime p := (h.1.coprime_iff_not_dvd.mpr (fun f => h.2.not_ge (Nat.le_of_dvd dp f))).symm

theorem offDiagonal (d p q : ℕ) (dp : 0 < d) (hp : p.Prime ∧ d < p) (hq : q.Prime ∧ d < q)
    (ne : p ≠ q) :
    Mean (fun n => center d p n * center d q n * primeLog n) 0 := by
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
    Mean (fun n => center d p n * center d p n * primeLog n) (rho p-(rho p)^2) := by
  have f := progression p d hp.1.pos (cr d p hp dp)
  apply ((f.scale (1-2*rho p)).add (total.scale (rho p^2))).replace
  · intro n
    by_cases pa : n ≡ d [MOD p]
    · simp only [ap,center,if_pos pa]; ring
    simp only [ap,center,if_neg pa]; ring
  unfold rho
  ring

theorem variance (d : ℕ) (P : Finset ℕ) (dp : 0 < d) (good : ∀ p ∈ P, p.Prime ∧ d < p) :
    Mean (square d P) (∑ p ∈ P, (rho p-rho p^2)) := by
  have row (p : ℕ) (hp : p ∈ P) :
      Mean (fun n => ∑ q ∈ P, center d p n * center d q n * primeLog n)
        (rho p-rho p^2) := by
    have e : ∑ q ∈ P, (if p=q then rho p-rho p^2 else 0) = rho p-rho p^2 := by simp [hp]
    apply (mean_sum P (fun q n => center d p n * center d q n * primeLog n)
      (fun q => if p=q then rho p-rho p^2 else 0) ?_).replace (fun _ => rfl) e
    intro q hq
    by_cases h : p=q
    · subst q
      rw [if_pos rfl]
      exact diagonal d p dp (good p hp)
    rw [if_neg h]
    exact offDiagonal d p q dp (good p hp) (good q hq) h
  apply (mean_sum P (fun p n => ∑ q ∈ P, center d p n * center d q n * primeLog n)
      (fun p => rho p-rho p^2) row).replace _ rfl
  intro n
  unfold square
  rw [pow_two,sum_mul,sum_mul]
  apply sum_congr rfl
  intro p _
  rw [mul_sum,sum_mul]


private theorem large (d : ℕ) (B : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ d < p) ∧ B < ∑ p ∈ P, rho p := by
  by_contra! h
  have one := HarmonicProgressions.primes (q:=1) (a:=(1:ZMod 1)) isUnit_one
  apply one
  apply (summable_nat_add_iff (d+1)).mp
  apply summable_of_sum_le (c:=B)
  · intro n
    change (0:ℝ) ≤ if (n+(d+1)).Prime ∧ (↑(n+(d+1):ℕ):ZMod 1)=1 then (↑(n+(d+1):ℕ):ℝ)⁻¹ else 0
    split <;> positivity
  intro u
  let S := u.image (fun i => i+(d+1))
  let P := S.filter Nat.Prime
  have good (p : ℕ) (hp : p ∈ P) : p.Prime ∧ d < p := by
    obtain ⟨mem,pr⟩ := mem_filter.mp hp
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    exact ⟨pr,by omega⟩
  apply le_trans _ (h P good)
  rw [show P=S.filter Nat.Prime by rfl,sum_filter]
  unfold S
  rw [sum_image (by intro i _ j _ e;exact Nat.add_right_cancel e)]
  apply sum_le_sum
  intro i _
  by_cases pr : (i+(d+1)).Prime
  · rw [if_pos ⟨pr,Subsingleton.elim _ _⟩,if_pos pr,rho]
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast Nat.totient_pos.mpr pr.pos)
      (by exact_mod_cast Nat.totient_le (i+(d+1)))
  rw [if_neg (fun e => pr e.1),if_neg pr]

theorem collision (d : ℕ) (dp : 0 < d) : Mean (pair d) 0 := by
  apply below
  · intro n
    unfold pair
    split
    · exact primeLog_nonneg n
    exact le_rfl
  intro ε hp
  obtain ⟨P,good,big⟩ := large d (1/ε)
  let A := ∑ p ∈ P, rho p
  let T := d + P.sup id
  have high : 0 < A := lt_trans (by positivity : 0 < 1/ε) big
  have r := ((variance d P dp good).scale ((A^2)⁻¹)).add (finite_part primeLog T)
  refine ⟨_,_,r,?_,?_⟩
  · rw [add_zero]
    have le : ∑ p ∈ P, (rho p-rho p^2) ≤ A :=
      sum_le_sum (fun p _ => sub_le_self _ (sq_nonneg _))
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left le (by positivity))
    rw [inv_mul_eq_div,div_lt_iff₀ (by positivity)]
    have u := (div_lt_iff₀ hp).mp big
    change 1 < A*ε at u
    nlinarith only [mul_lt_mul_of_pos_right u high]
  intro n
  have pn := primeLog_nonneg n
  have nn : 0 ≤ (A^2)⁻¹*square d P n :=
    mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) pn)
  by_cases lo : n ≤ T
  · rw [if_pos lo,pair]
    split <;> linarith
  rw [if_neg lo,add_zero,pair]
  by_cases pr : (n-d).Prime
  · rw [if_pos pr]
    have avoid (p : ℕ) (hp : p ∈ P) : ¬ n ≡ d [MOD p] := by
      intro mod
      have l : p ≤ P.sup id := le_sup (f:=id) hp
      have dz : d ≤ n := by unfold T at lo;omega
      have dv := (Nat.modEq_iff_dvd' dz).mp mod.symm
      rcases (Nat.dvd_prime pr).mp dv with e|e
      · exact (good p hp).1.ne_one e
      unfold T at lo
      omega
    have eq : ∑ p ∈ P, center d p n = - A := by
      unfold A
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun p hp => by simp [center,avoid p hp]
    rw [square,eq,neg_sq,← mul_assoc,inv_mul_cancel₀ (by positivity),one_mul]
  rw [if_neg pr]
  exact nn


private theorem le_ap (a m k q : ℕ) :
    firstWeight a m k q ≤ ap m (a+SafeWindows.S k) q := by
  unfold firstWeight ap
  split
  · next h =>
      have e := h.2.1.add_right (SafeWindows.S k)
      rw [Nat.sub_add_cancel h.1] at e
      rw [if_pos e]
  split
  · exact primeLog_nonneg _
  exact le_rfl

private theorem pairNonneg (d n : ℕ) : 0 ≤ pair d n := by
  unfold pair
  split
  · exact primeLog_nonneg _
  exact le_rfl

private theorem error_bound (a m j q : ℕ) :
    ap m (a+SafeWindows.S (j+1)) q - firstWeight a m (j+1) q ≤
      (if q ≤ SafeWindows.S (j+1) then primeLog q else 0) +
      ∑ i ∈ Icc 1 j, pair (SafeWindows.S (j+1)-SafeWindows.S i) q := by
  have pos := primeLog_nonneg q
  have upper : ap m (a+SafeWindows.S (j+1)) q ≤ primeLog q := by unfold ap;split <;> first | assumption | rfl
  have lower : 0 ≤ firstWeight a m (j+1) q := by unfold firstWeight;split <;> first | assumption | rfl
  have rest : 0 ≤ ∑ i ∈ Icc 1 j, pair (SafeWindows.S (j+1)-SafeWindows.S i) q :=
    sum_nonneg (fun _ _ => pairNonneg _ _)
  by_cases lo : q ≤ SafeWindows.S (j+1)
  · rw [if_pos lo];linarith
  rw [if_neg lo,zero_add]
  by_cases done : ∀ i, 1 ≤ i → i < j+1 → ¬(q-SafeWindows.S (j+1)+SafeWindows.S i).Prime
  · by_cases eq : q ≡ a+SafeWindows.S (j+1) [MOD m]
    · by_cases pq : q.Prime
      · have e := Nat.sub_add_cancel (show SafeWindows.S (j+1) ≤ q by omega)
        have h : q-SafeWindows.S (j+1) ≡ a [MOD m] := by
          apply Nat.ModEq.add_right_cancel' (SafeWindows.S (j+1))
          rw [e];exact eq
        have first : First (q-SafeWindows.S (j+1)) (j+1) :=
          ⟨by omega,by rw [e];exact pq,done⟩
        rw [firstWeight,if_pos ⟨by omega,h,first⟩]
        linarith
      have z : primeLog q = 0 := by simp [primeLog,pq]
      linarith
    have z : ap m (a+SafeWindows.S (j+1)) q = 0 := by simp [ap,eq]
    linarith
  push Not at done
  obtain ⟨i,hi,lt,hit⟩ := done
  have le := monoS (show i ≤ j+1 by omega)
  have e : q - (SafeWindows.S (j+1)-SafeWindows.S i) = q-SafeWindows.S (j+1)+SafeWindows.S i := by omega
  have hh : pair (SafeWindows.S (j+1)-SafeWindows.S i) q = primeLog q := by rw [pair,e,if_pos hit]
  have z := single_le_sum (f:=fun i => pair (SafeWindows.S (j+1)-SafeWindows.S i) q)
    (fun _ _ => pairNonneg _ _) (show i ∈ Icc 1 j from mem_Icc.mpr ⟨hi,by omega⟩)
  linarith

/-- Among primes q in the prescribed reduced progression, all but a set
of ordinary logarithmically weighted mean zero realise the given first success at q-S(k). -/
theorem first_mean (a m j : ℕ) (hm : 0 < m)
    (cp : (a+SafeWindows.S (j+1)).Coprime m) (hj : 0 < Nat.nth IsSafePrime j) :
    Mean (firstWeight a m (j+1)) (m.totient:ℝ)⁻¹ := by
  have h := progression m (a+SafeWindows.S (j+1)) hm cp
  have err : Mean (fun q => ap m (a+SafeWindows.S (j+1)) q - firstWeight a m (j+1) q) 0 := by
    apply below (fun q => sub_nonneg.mpr (le_ap _ _ _ _))
    intro ε hp
    have hs := mean_sum (Icc 1 j) (fun i => pair (SafeWindows.S (j+1)-SafeWindows.S i)) (fun _ => 0) (by
      intro i hi
      have le := monoS (mem_Icc.mp hi).2
      apply collision
      rw [succS]; omega)
    exact ⟨_,_,(finite_part primeLog (SafeWindows.S (j+1))).add hs,by simpa using hp,error_bound a m j⟩
  apply (h.sub err).replace
  · intro q
    ring
  simp


end OrdinaryPrimeCounts
