import SequenceSieve
import Compare
import Envelope
import IndexSums
namespace A337121Sieve
open Finset A337121Upper Real

noncomputable def scale (W Y : ℕ) := primeProd W^3 * ((primeProd Y)⁻¹)^3 * exp (6/log 2)

private lemma scale_pos (W Y : ℕ) : 0 < scale W Y := by
  unfold scale
  have := prod_pos' W
  have := prod_pos' Y
  positivity

private lemma scaled {W Y h : ℕ} (hp : 0 < h) (yp : 2 ≤ Y) (cut : log h ≤ Y) :
    primeProd W^3*penalty h ≤ scale W Y := by
  unfold scale
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (penalty_cutoff hp yp cut) (pow_nonneg (prod_pos' W).le _)

theorem weighted_total {p H W Y : ℕ} (ph : p ≤ H*H) (hp : H ≤ p) (hw : 1 < W) (wh : W ≤ H)
    (yp : 2 ≤ Y) (cut : log ((30*(p+1)^4:ℕ):ℝ) ≤ Y)
    {K : ℝ} (Kp : 0 < K) (clip : ∀ {m W : ℕ}, 0 < m → 2 ≤ W →
      (primeProd (min m W))⁻¹ ≤ K*log (2*(m:ℝ))) :
    ((pairs p).card:ℝ) ≤
      scale W Y * ((20*K+4)*(p:ℝ)*(1+log (2*(H:ℝ)))) +
      ((2*H+2:ℕ):ℝ)*errorTerm W := by
  have pp : 0 < p := by omega
  have H2 : 2 ≤ H := by omega
  have Hpos : 0 < H := by omega
  have sc := (scale_pos W Y).le
  have exc : 0 ≤ errorTerm W := by unfold errorTerm; positivity
  let I := insert 1 H.primesLE
  let J := Icc 2 H
  have low (m) (hm : m∈I) : smallBound p m W ≤ (2*scale W Y*K)*(((p/m+1:ℕ):ℝ)*log (2*(m:ℝ)))+errorTerm W := by
    have le : m ≤ H := (mem_insert.mp hm).elim (fun e => by omega) (fun h => (Nat.mem_primesLE.mp h).1)
    have mp : 0 < m := (mem_insert.mp hm).elim (fun e => by omega) (fun h => (Nat.mem_primesLE.mp h).2.pos)
    have z := small_comparison (p:=p) (W:=W) mp
    have hpos : 0 < 30*m*(p+m) := by positivity
    have cmp : 30*m*(p+m) ≤ 30*(p+1)^4 := by
      have u : m ≤ p := le.trans hp
      calc 30*m*(p+m) ≤ 30*p*(p+p) := by gcongr
           _ ≤ _ := by nlinarith only [sq_nonneg p, Nat.zero_le (p^3),Nat.zero_le (p^4)]
    have cut' := (Real.log_le_log (by exact_mod_cast hpos) (Nat.cast_le.mpr cmp)).trans cut
    have prod := z.trans (scaled (W:=W) hpos yp cut')
    change smallProd p m W*primeProd (min m W) ≤ scale W Y at prod
    have l := (le_div_iff₀ (prod_pos' _)).mpr prod
    rw [div_eq_mul_inv] at l
    have ratio := l.trans (mul_le_mul_of_nonneg_left (clip mp hw) sc)
    unfold smallBound
    refine add_le_add ?_ le_rfl
    calc _ ≤ 2*((p/m+1:ℕ):ℝ)*(scale W Y*(K*log (2*(m:ℝ)))) := by gcongr
         _ = _ := by ring
  have high (k) (hk : k∈J) : largeBound p k W ≤ (2*scale W Y)*((p/k+1:ℕ):ℝ)+errorTerm W := by
    obtain ⟨kl,kh⟩ := mem_Icc.mp hk
    have kp : 0 < k := by omega
    have k1 : 0 < k-1 := by omega
    have hpos : 0 < 30*p*k*(k+1)*(k-1) := by positivity
    have cmp : 30*p*k*(k+1)*(k-1) ≤ 30*(p+1)^4 := by
      calc _ ≤ 30*(p+1)*(p+1)*(p+1)*(p+1) := by gcongr <;> omega
           _ = _ := by ring
    have cut' := (Real.log_le_log (by exact_mod_cast hpos) (Nat.cast_le.mpr cmp)).trans cut
    have ratio := (large_comparison (W:=W) pp kl).trans (scaled hpos yp cut')
    change largeProd p k W ≤ scale W Y at ratio
    unfold largeBound
    refine add_le_add ?_ le_rfl
    calc _ ≤ 2*((p/k+1:ℕ):ℝ)*scale W Y := by gcongr
         _ = _ := by ring
  have left := sum_le_sum low
  have right := sum_le_sum high
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at left right
  have si := small_index H2 hp
  have li := large_index H2 hp
  change (∑ m∈I,_) ≤ _ at si
  change (∑ k∈J,_) ≤ _ at li
  have r := (pairs_sieve _ _ _ ph hw wh).trans (add_le_add left right)
  have st := mul_le_mul_of_nonneg_left si (show 0 ≤ 2*scale W Y*K by positivity)
  have lt := mul_le_mul_of_nonneg_left li (show 0 ≤ 2*scale W Y by positivity)
  have cnt : I.card+J.card ≤ 2*H+2 := by
    have a := card_insert_le 1 H.primesLE
    have b : H.primesLE.card ≤ (range (H+1)).card := card_le_card (fun q hq => mem_range.mpr (by have := (Nat.mem_primesLE.mp hq).1; omega))
    simp only [card_range] at b
    change (insert 1 H.primesLE).card+(Icc 2 H).card≤_
    rw [Nat.card_Icc]
    omega
  have ce : (I.card:ℝ)+J.card ≤ ((2*H+2:ℕ):ℝ) := by exact_mod_cast cnt
  have incl : log H ≤ log (2*(H:ℝ)) := Real.log_le_log (by exact_mod_cast Hpos) (by linarith [Nat.cast_nonneg (α:=ℝ) H])
  have lg : 0 ≤ log (2*(H:ℝ)) := Real.log_nonneg (by
    have x : (2:ℝ) ≤ H := by exact_mod_cast H2
    linarith)
  have pp' := Nat.cast_nonneg (α:=ℝ) p
  nlinarith only [r,st,lt,mul_le_mul_of_nonneg_right ce exc,
    mul_le_mul_of_nonneg_left incl (show 0 ≤ 4*scale W Y*p by positivity),
    mul_nonneg (mul_nonneg sc Kp.le) pp', mul_nonneg (mul_nonneg sc pp') lg]

end A337121Sieve
