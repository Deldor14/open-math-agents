import Masks
import Penalty
namespace A337121Sieve
open Finset

private theorem three {q : ℕ} (big : 5<q) :
    0 ≤ 1-(3:ℝ)/q ∧ 1-(3:ℝ)/q ≤ base q^3 := by
  let t := 1/(q:ℝ)
  have qpos : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have tq : (q:ℝ)≥6 := by exact_mod_cast big
  have t0 : 0≤t := by dsimp [t]; positivity
  have t1 : t≤1 := (div_le_one qpos).mpr (by linarith)
  change 0 ≤ _ ∧ _ ≤ (1-t)^3
  have id : (3:ℝ)/q=3*t := by unfold t; ring
  rw [id]
  refine ⟨?_,?_⟩
  · have := (div_le_one qpos).mpr (by linarith : (3:ℝ)≤q)
    linarith
  · nlinarith only [mul_nonneg (sq_nonneg t) (show 0≤3-t by linarith)]

private theorem two {q : ℕ} (big : 5<q) :
    0 ≤ 1-(2:ℝ)/q ∧ 1-(2:ℝ)/q ≤ base q^2 := by
  have qpos : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have tq : (2:ℝ)≤q := by exact_mod_cast (show 2≤q by omega)
  refine ⟨sub_nonneg.mpr ((div_le_one qpos).mpr tq),?_⟩
  unfold base
  nlinarith only [sq_nonneg (1/(q:ℝ)),show (2:ℝ)/q=2*(1/q) by ring]

private lemma bad_small {q : ℕ} (qp : q.Prime) (sm : q≤5) : q∣30 := by
  interval_cases q <;> norm_num at *

private theorem incomplete (W h : ℕ) (hp : 0<h) (f : ℕ → ℝ)
    (nn : ∀ q ∈ W.primesLE, 0≤f q)
    (good : ∀ q ∈ W.primesLE, ¬q∣h → f q≤base q^3)
    (bad : ∀ q ∈ W.primesLE, f q≤1) :
    (∏ q ∈ W.primesLE,f q) ≤ primeProd W^3*penalty h := by
  classical
  let d := fun q : ℕ => if q∣h then (base q)⁻¹^3 else 1
  have row (q) (hq : q∈W.primesLE) : f q ≤ base q^3*d q := by
    by_cases b : q∣h
    · simp [d,b,←mul_pow,(base_pos (Nat.mem_primesLE.mp hq).2).ne',bad q hq]
    · simpa [d,b] using good q hq b
  have res := prod_le_prod nn row
  rw [prod_mul_distrib,prod_pow] at res
  apply res.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg (prod_nonneg fun q hq => (base_pos (Nat.mem_primesLE.mp hq).2).le) _)
  change (∏ q ∈ W.primesLE,if q∣h then (base q)⁻¹^3 else 1) ≤ _
  rw [←prod_filter]
  apply prod_le_prod_of_subset_of_one_le
  · intro q hq
    exact (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2.mem_primeFactors (mem_filter.mp hq).2 hp.ne'
  · intro q hq
    exact pow_nonneg (inv_nonneg.mpr (base_pos (Nat.mem_primesLE.mp (mem_filter.mp hq).1).2).le) _
  · intro q hq _
    exact one_le_pow₀ (base_inv_one (Nat.prime_of_mem_primeFactors hq))

theorem large_comparison {p k W : ℕ} (pos : 0<p) (kk : 2≤k) :
    (∏ q ∈ largePrimes p k W, (1-(3:ℝ)/q)) ≤ primeProd W^3 * penalty (30*p*k*(k+1)*(k-1)) := by
  classical
  let h := 30*p*k*(k+1)*(k-1)
  have hp : 0<h := by
    dsimp [h]
    have kp : 0 < k := by omega
    have km : 0 < k-1 := by omega
    positivity
  let P := fun q : ℕ => 5<q ∧ ¬q∣p ∧ ¬q∣k ∧ ¬q∣k+1 ∧ ¬q∣k-1
  let f := fun q : ℕ => if P q then 1-(3:ℝ)/q else 1
  have eq : (∏ q ∈ largePrimes p k W, (1-(3:ℝ)/q)) = ∏ q ∈ W.primesLE, f q := prod_filter ..
  rw [eq]
  apply incomplete W h hp f
  · intro q hq
    dsimp [f]; split_ifs with b
    · exact (three b.1).1
    norm_num
  · intro q hq nh
    have pr := (Nat.mem_primesLE.mp hq).2
    have bad : ¬q∣30 ∧ ¬q∣p ∧ ¬q∣k ∧ ¬q∣k+1 ∧ ¬q∣k-1 := by
      simpa only [h,pr.dvd_mul,not_or,and_assoc] using nh
    have big : 5<q := by by_contra! e; exact bad.1 (bad_small pr e)
    simp only [f,if_pos (show P q from ⟨big,bad.2⟩)]
    exact (three big).2
  · intro q hq; dsimp [f]; split_ifs
    · exact sub_le_self _ (by positivity)
    rfl

theorem small_comparison {p m W : ℕ} (mp : 0 < m) :
    (∏ q ∈ smallPrimes p m W,(1-((if m<q then 3 else 2):ℝ)/q))*primeProd (min m W) ≤
      primeProd W^3 * penalty (30*m*(p+m)) := by
  classical
  let h := 30*m*(p+m)
  have hp : 0<h := by dsimp [h]; positivity
  let P := fun q : ℕ => 5<q ∧ ¬q∣m ∧ ¬q∣p+m
  let F := fun q : ℕ => if P q then 1-((if m<q then 3 else 2):ℝ)/q else 1
  let J := fun q : ℕ => if q ≤ m then base q else 1
  have eql : (∏ q ∈ smallPrimes p m W,(1-((if m<q then 3 else 2):ℝ)/q)) =
    ∏ q ∈ W.primesLE,F q := prod_filter ..
  have eqr : primeProd (min m W)=∏ q ∈ W.primesLE,J q := by
    change _ = ∏ q ∈ W.primesLE, if q ≤ m then base q else 1
    rw [←prod_filter]
    unfold primeProd
    congr 1; ext q; simp only [mem_filter,Nat.mem_primesLE,le_min_iff]; tauto
  rw [eql,eqr,←prod_mul_distrib]
  apply incomplete W h hp
  · intro q hq
    have bp := (base_pos (Nat.mem_primesLE.mp hq).2).le
    apply mul_nonneg
    · by_cases yes : P q
      · by_cases x : m<q
        · simpa only [F,if_pos yes,if_pos x] using (three yes.1).1
        · simpa only [F,if_pos yes,if_neg x] using (two yes.1).1
      simp [F,yes]
    · dsimp [J]; split_ifs <;> first | exact bp | norm_num
  · intro q hq nh
    have pr := (Nat.mem_primesLE.mp hq).2
    have bad : ¬q∣30 ∧ ¬q∣m ∧ ¬q∣p+m := by simpa only [h,pr.dvd_mul,not_or,and_assoc] using nh
    have big : 5<q := by by_contra! e; exact bad.1 (bad_small pr e)
    have yes : P q := ⟨big,bad.2⟩
    by_cases x : m<q
    · simpa [F,J,yes,x,not_le.mpr x] using (three big).2
    · simp only [F,J,if_pos yes,if_neg x,if_pos (le_of_not_gt x)]
      simpa only [pow_succ (base q) 2] using mul_le_mul_of_nonneg_right (two big).2 (base_pos pr).le
  · intro q hq
    have fj : F q≤1 := by dsimp [F]; split_ifs <;> first | rfl | exact sub_le_self _ (by positivity)
    have j : 0≤J q := by dsimp [J]; split_ifs <;> first | exact (base_pos (Nat.mem_primesLE.mp hq).2).le | norm_num
    have ju : J q≤1 := by dsimp [J]; split_ifs <;> first | rfl | apply base_le
    exact (mul_le_mul_of_nonneg_right fj j).trans (by simpa using ju)

end A337121Sieve
