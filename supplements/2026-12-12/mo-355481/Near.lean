import NearTargets
import Pay
import Guard

/-!
An explicit high-girth bound with the extra log-log factor.
Compare Seymour, Packing directed circuits fractionally, Combinatorica 15 (1995).
The proof uses reverse balls and the logarithm of a logarithmic volume ratio.
-/
open OMA.S_mo_355481 Finset Real
namespace ReverseBall

theorem near : NearFeedback := by
  intro n A k hk girth
  let z := log (10*k)
  have hk0 : 0 < k := by linarith
  have hz : 1 ≤ z := by
    have := Real.log_le_log (by norm_num : (0:ℝ) < 2*2) (show 2*2 ≤ 10*k by linarith)
    rw [Real.log_mul (by norm_num) (by norm_num)] at this
    unfold z
    linarith [log_two_lb]
  have hz0 : 0 < z := by linarith
  have hw : 1 ≤ 1 + log z := by linarith [Real.log_nonneg hz]
  have hw0 : 0 < 1 + log z := by linarith
  by_cases sm : (A.card : ℝ) ≤ 80*k*z*(1+log z)
  · refine ⟨A,Subset.rfl,?_,sm⟩
    rintro l ⟨t,rfl,v,hv⟩
    simpa using hv 0
  have large : 5*k ≤ (A.card : ℝ) := by
    have u : 1 ≤ z*(1+log z) := one_le_mul_of_one_le_of_one_le hz hw
    linarith [mul_le_mul_of_nonneg_left u hk0.le]
  let L := ⌊(A.card : ℝ) / (5*k)⌋₊
  have hL : 0 < L := Nat.floor_pos.mpr ((one_le_div (by positivity)).mpr large)
  have hL' : (1:ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0:ℝ) < L := by positivity
  have lo : (L:ℝ) * (5*k) ≤ A.card :=
    (le_div_iff₀ (by positivity)).mp (Nat.floor_le (by positivity))
  have hi : (A.card : ℝ) < ((L:ℝ)+1) * (5*k) :=
    (div_lt_iff₀ (by positivity)).mp (Nat.lt_floor_add_one _)
  have hm : (A.card : ℝ) ≤ (L:ℝ) * (10*k) := by nlinarith
  have hM : (L:ℝ) ≤ A.card := by nlinarith
  have long : ∀ l, HasCycleOfLength A l → 4*L < l := by
    intro l hl
    have := girth l hl
    have h : (4:ℝ) * L < l := by
      apply lt_of_mul_lt_mul_left _ hk0.le
      nlinarith
    exact_mod_cast h
  have bound : log A.card - log L ≤ z := by
    have h := Real.log_le_log (hL0.trans_le hM) hm
    rw [Real.log_mul hL0.ne' (by positivity)] at h
    unfold z
    linarith
  let a := 8 * (1+log z) / L
  have ha : 0 < a := div_pos (by positivity) hL0
  have cost : (L:ℝ) * a = 8 * (1+log z) := mul_div_cancel₀ _ hL0.ne'
  have small : a*z ≤ 1 := by
    apply le_of_mul_le_mul_left _ hL0
    rw [← mul_assoc,cost,mul_one]
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < 10*k by positivity)
    linarith
  obtain ⟨X,hX,nX,cX⟩ := finite_log hL hz ha small cost A long bound
  refine ⟨X,hX,nX,?_⟩
  rw [max_eq_right hM] at cX
  calc
    _ ≤ a * ((A.card : ℝ) * (log A.card - log L)) := cX
    _ ≤ a * ((A.card : ℝ) * z) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left bound (by positivity)) ha.le
    _ ≤ a * (((L:ℝ)*(10*k)) * z) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hm hz0.le) ha.le
    _ = 80*k*z*(1+log z) := by
      rw [← mul_assoc,← mul_assoc,mul_comm a (L:ℝ),cost]
      ring
end ReverseBall

#oma_guard proof ReverseBall.near NearFeedback
#print axioms ReverseBall.finite_log
#print axioms ReverseBall.near
