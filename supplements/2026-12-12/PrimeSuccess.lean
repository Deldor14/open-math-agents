import PrimeVariance

namespace SafeDensity
open Filter Topology Finset

theorem primeLog_nonneg (n : ℕ) : 0 ≤ primeLog n := by
  by_cases h : n.Prime
  · rw [primeLog,if_pos h]
    exact Real.log_nonneg (by exact_mod_cast h.one_le)
  simp [primeLog,h]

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

theorem finite_part (f : ℕ → ℝ) (T : ℕ) :
    Residue (fun n => if n ≤ T then f n else 0) 0 := by
  apply tiny
  apply (summable_nat_add_iff (T+1)).mp
  have h (n : ℕ) : ¬ n+(T+1) ≤ T := by omega
  simp [h]

theorem below {f : ℕ → ℝ} (pos : ∀ n, 0 ≤ f n)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ g : ℕ → ℝ, ∃ c : ℝ,
      Residue g c ∧ c < ε ∧ ∀ n, f n ≤ g n) : Residue f 0 := by
  have summ {x : ℝ} (hx : 1 < x) : Summable (fun n => f n/(n:ℝ)^x) := by
    obtain ⟨g,c,h,_,le⟩ := approx 1 one_pos
    exact Summable.of_nonneg_of_le (fun n => div_nonneg (pos n) (by positivity))
      (fun n => div_le_div_of_nonneg_right (le n) (by positivity)) (h.summable hx)
  refine ⟨summ,tendsto_order.mpr ⟨?_,?_⟩⟩
  · intro a ha
    filter_upwards [right] with x hx
    exact ha.trans_le (mul_nonneg (sub_pos.mpr hx).le (tsum_nonneg
      (fun n => div_nonneg (pos n) (by positivity))))
  intro b hb
  obtain ⟨g,c,h,small,le⟩ := approx b hb
  filter_upwards [right,h.limit.eventually (gt_mem_nhds small)] with x hx less
  apply lt_of_le_of_lt _ less
  exact mul_le_mul_of_nonneg_left ((summ hx).tsum_le_tsum
    (fun n => div_le_div_of_nonneg_right (le n) (by positivity)) (h.summable hx)) (sub_pos.mpr hx).le

noncomputable def pair (d n : ℕ) := if (n-d).Prime then primeLog n else 0

/-- An elementary second-moment sieve in the Dirichlet measure of primes.
For every fixed positive separation, two primes contribute zero residue. -/
theorem collision (d : ℕ) (dp : 0 < d) : Residue (pair d) 0 := by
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

end SafeDensity
#print axioms SafeDensity.collision

namespace SafeDensity
open Finset SafeWindows OMA.S_oeis_a066868
open scoped Classical

noncomputable def firstWeight (a m k q : ℕ) :=
  if S k ≤ q ∧ (q-S k) ≡ a [MOD m] ∧ First (q-S k) k then primeLog q else 0

private theorem le_ap (a m k q : ℕ) :
    firstWeight a m k q ≤ ap m (a+S k) q := by
  unfold firstWeight ap
  split
  · next h =>
      have e := h.2.1.add_right (S k)
      rw [Nat.sub_add_cancel h.1] at e
      rw [if_pos e]
  split
  · exact primeLog_nonneg _
  exact le_rfl

theorem pair_nonneg (d n : ℕ) : 0 ≤ pair d n := by
  unfold pair
  split
  · exact primeLog_nonneg _
  exact le_rfl

private theorem error_bound (a m j q : ℕ) :
    ap m (a+S (j+1)) q - firstWeight a m (j+1) q ≤
      (if q ≤ S (j+1) then primeLog q else 0) +
      ∑ i ∈ Icc 1 j, pair (S (j+1)-S i) q := by
  have pos := primeLog_nonneg q
  have upper : ap m (a+S (j+1)) q ≤ primeLog q := by unfold ap;split <;> first | assumption | rfl
  have lower : 0 ≤ firstWeight a m (j+1) q := by unfold firstWeight;split <;> first | assumption | rfl
  have rest : 0 ≤ ∑ i ∈ Icc 1 j, pair (S (j+1)-S i) q :=
    sum_nonneg (fun _ _ => pair_nonneg _ _)
  by_cases lo : q ≤ S (j+1)
  · rw [if_pos lo];linarith
  rw [if_neg lo,zero_add]
  by_cases done : ∀ i, 1 ≤ i → i < j+1 → ¬(q-S (j+1)+S i).Prime
  · by_cases eq : q ≡ a+S (j+1) [MOD m]
    · by_cases pq : q.Prime
      · have e := Nat.sub_add_cancel (show S (j+1) ≤ q by omega)
        have h : q-S (j+1) ≡ a [MOD m] := by
          apply Nat.ModEq.add_right_cancel' (S (j+1))
          rw [e];exact eq
        have first : First (q-S (j+1)) (j+1) :=
          ⟨by omega,by rw [e];exact pq,done⟩
        rw [firstWeight,if_pos ⟨by omega,h,first⟩]
        linarith
      have z : primeLog q = 0 := by simp [primeLog,pq]
      linarith
    have z : ap m (a+S (j+1)) q = 0 := by simp [ap,eq]
    linarith
  push Not at done
  obtain ⟨i,hi,lt,hit⟩ := done
  have le := monoS (show i ≤ j+1 by omega)
  have e : q - (S (j+1)-S i) = q-S (j+1)+S i := by omega
  have hh : pair (S (j+1)-S i) q = primeLog q := by rw [pair,e,if_pos hit]
  have z := single_le_sum (f:=fun i => pair (S (j+1)-S i) q)
    (fun _ _ => pair_nonneg _ _) (show i ∈ Icc 1 j from mem_Icc.mpr ⟨hi,by omega⟩)
  linarith

/-- Among primes q in the prescribed reduced progression, all but a set
of Dirichlet residue zero realise the given first success at q-S(k). -/
theorem first_residue (a m j : ℕ) (hm : 0 < m)
    (cp : (a+S (j+1)).Coprime m) (hj : 0 < Nat.nth IsSafePrime j) :
    Residue (firstWeight a m (j+1)) (m.totient:ℝ)⁻¹ := by
  have h := progression m (a+S (j+1)) hm cp
  have err : Residue (fun q => ap m (a+S (j+1)) q - firstWeight a m (j+1) q) 0 := by
    apply below (fun q => sub_nonneg.mpr (le_ap _ _ _ _))
    intro ε hp
    have hs := residue_sum (Icc 1 j) (fun i => pair (S (j+1)-S i)) (fun _ => 0) (by
      intro i hi
      have le := monoS (mem_Icc.mp hi).2
      apply collision
      rw [succS]; omega)
    exact ⟨_,_,(finite_part primeLog (S (j+1))).add hs,by simpa using hp,error_bound a m j⟩
  apply (h.sub err).replace
  · intro q
    ring
  simp

end SafeDensity
#print axioms SafeDensity.first_residue
