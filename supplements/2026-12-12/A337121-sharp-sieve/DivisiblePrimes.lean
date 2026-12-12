import APScore
import Mathlib
namespace A337121Sieve
open Finset Real

def divisiblePrimes (a X d : ℕ) := X.primesLE.filter fun m => d∣a+m

private theorem to_shifts (a X d : ℕ) (dp : 0<d) :
    divisiblePrimes a X d ⊆ ProgressionSieve.shifts (-(a:ZMod d)).val d X 0 := by
  letI : NeZero d := ⟨dp.ne'⟩
  intro m hm
  obtain ⟨hm,dv⟩ := mem_filter.mp hm
  obtain ⟨le,pm⟩ := Nat.mem_primesLE.mp hm
  have zero := (ZMod.natCast_eq_zero_iff (a+m) d).mpr dv
  push_cast at zero
  have eq : (m:ZMod d) = -(a:ZMod d) := by linear_combination zero
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨pm.pos,le⟩,?_,by simpa using pm⟩
  change m%d = (-(a:ZMod d)).val%d
  rw [←ZMod.val_natCast,Nat.mod_eq_of_lt (-(a:ZMod d)).val_lt,eq]

theorem trivial_count (a X d : ℕ) (dp : 0<d) :
    (divisiblePrimes a X d).card ≤ X/d+1 := by
  have le := (card_le_card (to_shifts a X d dp)).trans (ProgressionSieve.shift_le _ _ _ _)
  have last : (ProgressionSieve.good ((-(a:ZMod d)).val%d+0) d (X/d)).card ≤ (Icc 0 (X/d)).card :=
    card_le_card (filter_subset _ _)
  simpa [Nat.card_Icc] using le.trans last

theorem uniform_prime_count : ∃ U : ℕ, ∀ {a X d : ℕ}, U≤X → 0<d → d*d≤X →
    ((divisiblePrimes a X d).card:ℝ)*(d.totient:ℝ)*log X ≤ 9*X := by
  obtain ⟨B,hB⟩ := ProgressionSieve.brun (by norm_num : (0:ℝ)<1)
  let T := B+2
  refine ⟨2*T*T,?_⟩
  intro a X d large dp sq
  let k := X/d
  have dk : d≤k := (Nat.le_div_iff_mul_le dp).mpr sq
  have kp : 0<k := dp.trans_le dk
  have prod := Nat.div_add_mod X d
  have rem := Nat.mod_lt X dp
  have xmax : X≤2*(k*k) := by
    have e : X≤d*k+d*k := by
      have := Nat.le_mul_of_pos_right d kp
      change d*k+X%d=X at prod
      omega
    exact e.trans (by nlinarith only [Nat.mul_le_mul_right k dk])
  have tk : T≤k := by
    by_contra! h
    have small := Nat.mul_self_lt_mul_self h
    nlinarith only [small,large,xmax]
  have bt := hB (-(a:ZMod d)).val d X 0 dp (show B≤k by dsimp [T] at tk;omega)
  have r : ((divisiblePrimes a X d).card:ℝ) ≤ (ProgressionSieve.shifts (-(a:ZMod d)).val d X 0).card :=
    by exact_mod_cast card_le_card (to_shifts a X d dp)
  have kr : (2:ℝ)≤k := by exact_mod_cast (show 2≤k by dsimp [T] at tk;omega)
  have kl : log 2≤log k := Real.log_le_log (by norm_num) kr
  have kpos : (0:ℝ)<k := by exact_mod_cast kp
  have Xp : 0<X := (Nat.mul_pos dp dp).trans_le sq
  have logx := Real.log_le_log (show (0:ℝ)<X by exact_mod_cast Xp)
    (show (X:ℝ)≤2*((k:ℝ)*(k:ℝ)) by exact_mod_cast xmax)
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_mul kpos.ne' kpos.ne'] at logx
  have lk : 0≤log k := Real.log_nonneg (by linarith)
  have pr : 0≤((divisiblePrimes a X d).card:ℝ)*(d.totient:ℝ) := by positivity
  have lo := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left r (Nat.cast_nonneg d.totient)) lk
  change (d.totient:ℝ)*_ *log k ≤ (2+1)*X at bt
  nlinarith only [bt,lo,mul_le_mul_of_nonneg_left (show log X≤3*log k by linarith) pr]

end A337121Sieve
