import LocalIndices
import Choice
namespace A337121Sieve
open Finset Real A337121Upper OMA.S_oeis_a337121

/-- Average the exceptional prime factors before applying the prime product bound. -/
theorem average_sieve : ∃ A : ℝ, 0<A ∧ ∀ {p H W Y : ℕ}, p.Prime →
    1<W → W≤H → H≤p → p≤H*H → 2≤Y → log ((30*(p+1)^4:ℕ):ℝ)≤Y →
    1≤log p → log Y≤16*(1+log (log p)) →
    ((pairs p).card:ℝ) ≤ A*(p:ℝ)*log p*(primeProd W)^3 + ((2*H+2:ℕ):ℝ)*errorTerm W := by
  obtain ⟨K,kp,hk⟩ := clipped_inverse
  obtain ⟨B,bp,small⟩ := small_average
  obtain ⟨D,dp,large⟩ := large_average
  refine ⟨2*K*B+4*D,by positivity,?_⟩
  intro p H W Y pr ww wh hp ph yy cut lp ly
  let I := insert 1 H.primesLE
  let J := Icc 2 H
  let Q := primeProd W ^ 3
  have qp : 0<Q := pow_pos (prod_pos' _) _
  have ep : 0≤errorTerm W := by unfold errorTerm;positivity
  have low (m) (hm : m∈I) : smallBound p m W ≤ (2*Q*K)*indexCost p m + errorTerm W := by
    have mp : 0 < m := (mem_insert.mp hm).elim (fun h => by omega) (fun h => (Nat.mem_primesLE.mp h).2.pos)
    have z := small_comparison (p:=p) (W:=W) mp
    change smallProd p m W*primeProd (min m W) ≤ Q*penalty _ at z
    have z' := (le_div_iff₀ (prod_pos' _)).mpr z
    rw [div_eq_mul_inv] at z'
    have r := z'.trans (mul_le_mul_of_nonneg_left (hk mp ww) (mul_nonneg qp.le (penalty_nonneg _)))
    apply add_le_add _ le_rfl
    exact (mul_le_mul_of_nonneg_left r (by positivity : 0≤2*((p/m+1:ℕ):ℝ))).trans_eq (by unfold indexCost;ring)
  let f := fun k : ℕ => ((p/k+1:ℕ):ℝ)*penalty (30*p*k*(k+1)*(k-1))
  have hi (k) (hk : k∈J) : largeBound p k W ≤ (2*Q)*f k+errorTerm W := by
    have z := large_comparison (W:=W) pr.pos (mem_Icc.mp hk).1
    change largeProd p k W ≤ Q*penalty _ at z
    apply add_le_add _ le_rfl
    exact (mul_le_mul_of_nonneg_left z (by positivity : 0≤2*((p/k+1:ℕ):ℝ))).trans_eq (by dsimp [f];ring)
  have st := sum_le_sum low
  have lt := sum_le_sum hi
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at st lt
  have z := (pairs_sieve _ _ _ ph ww wh).trans (add_le_add st lt)
  have ss := small (by omega : 2≤H) hp yy cut lp ly
  have ls := large pr (by omega : 2≤H) hp
  have lh : 1+log H ≤ 2*log p := by
    have hh : (0:ℝ)<H := by exact_mod_cast (show 0<H by omega)
    linarith [Real.log_le_log hh (Nat.cast_le.mpr hp)]
  have l := ls.trans (mul_le_mul_of_nonneg_left lh (by positivity))
  have s' := mul_le_mul_of_nonneg_left ss (by positivity : 0≤2*Q*K)
  have l' := mul_le_mul_of_nonneg_left l (by positivity : 0≤2*Q)
  change 2*Q*K*(∑ m∈I,indexCost p m) ≤ _ at s'
  change 2*Q*(∑ k∈J,f k) ≤ _ at l'
  have cnt : I.card+J.card ≤ 2*H+2 := by
    have a := card_insert_le 1 H.primesLE
    have b : H.primesLE.card ≤ (range (H+1)).card := card_le_card (fun q hq => mem_range.mpr (by have := (Nat.mem_primesLE.mp hq).1;omega))
    simp only [card_range] at b
    change (insert 1 H.primesLE).card+(Icc 2 H).card≤_
    rw [Nat.card_Icc];omega
  have ce : (I.card:ℝ)+J.card ≤ ((2*H+2:ℕ):ℝ) := by exact_mod_cast cnt
  change _ ≤ (2*K*B+4*D)*p*log p*Q+_
  nlinarith only [z,s',l',mul_le_mul_of_nonneg_right ce ep]

/-- Every sufficiently large prime parameter has the full two-logarithm bound. -/
theorem sharp_prime_upper : ∃ C : ℝ, 0<C ∧ ∀ p : ℕ, p.Prime → 2^256≤p →
    ((pairs p).card:ℝ)*(log p)^2 ≤ C*p := by
  obtain ⟨A,ap,avg⟩ := average_sieve
  obtain ⟨_,B,_,bp,mertens⟩ := product_estimate
  refine ⟨A*(512*B)^3+2^160,by positivity,?_⟩
  intro p pr big
  obtain ⟨W,H,Y,ww,wh,hp,ph,yy,cut,lw,ly,lp,err⟩ := dyadic_choice big
  have u := avg pr ww wh hp ph yy cut lp ly
  have q := (mertens W ww).2
  have g : primeProd W*log p ≤ 512*B := by
    linarith only [mul_le_mul_of_nonneg_left lw (prod_pos' W).le,mul_le_mul_of_nonneg_left q (by norm_num : (0:ℝ)≤512)]
  have v := pow_le_pow_left₀ (mul_nonneg (prod_pos' W).le (by linarith)) g 3
  have h := mul_le_mul_of_nonneg_right u (sq_nonneg (log p))
  rw [add_mul] at h
  change ((2*H+2:ℕ):ℝ)*errorTerm W*(log p)^2 ≤ _ at err
  apply h.trans
  calc _ = (A*p)*(primeProd W*log p)^3 + ((2*H+2:ℕ):ℝ)*errorTerm W*(log p)^2 := by ring
       _ ≤ (A*p)*(512*B)^3 + (2:ℝ)^160*p := add_le_add (mul_le_mul_of_nonneg_left v (by positivity)) err
       _ = _ := by ring

private lemma next_prime_if_pos {p : ℕ} (h : 0<nextPrime p) : (nextPrime p).Prime := by
  unfold nextPrime at *
  cases he : (List.range (2*p+2)).find? (fun q => decide (p<q ∧ Nat.Prime q)) with
  | none => rw [he] at h; exact False.elim ((Nat.lt_irrefl 0) h)
  | some q =>
    simp only [he,Option.getD_some]
    have prop := List.find?_some he
    exact (of_decide_eq_true prop).2

private lemma prime0_if_pos (n : ℕ) (h : 0<prime0 n) : (prime0 n).Prime := by
  cases n with
  | zero => decide
  | succ k => exact next_prime_if_pos h

/-- Sharp upper bound for the exact upstream sequence. -/
theorem oeis_sharp_upper : ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2^256 ≤ pr n →
    (a n:ℝ)*(log (pr n))^2 ≤ C*(pr n:ℝ) := by
  obtain ⟨C,cp,h⟩ := sharp_prime_upper
  refine ⟨C,cp,?_⟩
  intro n big
  rw [A337121Upper.original]
  exact h _ (prime0_if_pos _ (lt_of_lt_of_le (by decide : 0<2^256) big)) big

end A337121Sieve
