import Mathlib
namespace A337121Sieve
open Real

theorem dyadic_choice {p : ℕ} (big : 2^256 ≤ p) :
    ∃ W H Y : ℕ, 1 < W ∧ W ≤ H ∧ H ≤ p ∧ p ≤ H*H ∧ 2 ≤ Y ∧
      log ((30*(p+1)^4:ℕ):ℝ) ≤ Y ∧ log p ≤ 512*log W ∧
      log Y ≤ 16*(1+log (log p)) ∧ 1 ≤ log p ∧
      ((2*H+2:ℕ):ℝ)*((W:ℝ)+1+2*(W:ℝ)^48)*(log p)^2 ≤ (2:ℝ)^160*p := by
  let s := Nat.log 2 p / 256
  let W := 2^s
  let H := 2^(128*(s+1))
  let Y := 2048*(s+1)
  have pp : 0 < p := lt_of_lt_of_le (by positivity : 0 < 2^256) big
  have large := Nat.le_log_of_pow_le (by decide : 1 < 2) big
  have sp : 1 ≤ s := by dsimp [s]; omega
  have gr : 256*s ≤ Nat.log 2 p := by dsimp [s]; omega
  have ls : Nat.log 2 p < 256*(s+1) := by dsimp [s]; omega
  have low : W^256 ≤ p := by
    change (2^s)^256 ≤ p
    rw [←pow_mul,mul_comm s]
    exact Nat.pow_le_of_le_log pp.ne' gr
  have upper : p < (2:ℕ)^(256*(s+1)) := Nat.lt_pow_of_log_lt (by decide) ls
  have one : 1 < W := one_lt_pow₀ (by decide : 1 < 2) (by omega)
  have wh : W ≤ H := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hh : H ≤ W^256 := by
    dsimp [H,W]; rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ph : p ≤ H*H := by
    dsimp [H]; rw [←pow_add]
    simpa only [show 128*(s+1)+128*(s+1)=256*(s+1) by omega] using upper.le
  have hc : H=2^128*W^128 := by
    change 2^(128*(s+1))=2^128*(2^s)^128
    rw [show 128*(s+1)=128+s*128 by omega,pow_add,pow_mul]
  have Wpos : (0:ℝ) < W := by exact_mod_cast (show 0 < W by omega)
  have sr : (1:ℝ) ≤ s := by exact_mod_cast sp
  have hlo : (W:ℝ)^256 ≤ p := by exact_mod_cast low
  have loglow := Real.log_le_log (by positivity : 0 < (W:ℝ)^256) hlo
  rw [Real.log_pow] at loglow
  have logW : log W=(s:ℝ)*log 2 := by dsimp [W]; rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have pup : (p:ℝ) ≤ (2:ℝ)^(256*(s+1)) := by exact_mod_cast upper.le
  have logup := Real.log_le_log (show (0:ℝ) < p by exact_mod_cast pp) pup
  rw [Real.log_pow] at logup
  push_cast at logup
  have lk : (1/2:ℝ) ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have uk : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have logs : (s:ℝ) ≤ log p := by
    rw [logW] at loglow
    norm_num at loglow
    nlinarith only [sr,loglow,mul_le_mul_of_nonneg_left lk (show 0 ≤ (s:ℝ) by positivity)]
  have lpp : 1 ≤ log p := sr.trans logs
  have split : log p ≤ 512*log W := by
    rw [logW]
    nlinarith only [logup,mul_le_mul_of_nonneg_right sr (by linarith : 0 ≤ log 2)]
  have ylarge : 2 ≤ Y := by dsimp [Y];omega
  refine ⟨W,H,Y,one,wh,hh.trans low,ph,ylarge,?_,split,?_,lpp,?_⟩
  · have cmp : (p:ℝ)+1 ≤ 2*(p:ℝ) := by exact_mod_cast (show p+1 ≤ 2*p by omega)
    have lp := Real.log_le_log (by positivity : 0 < (p:ℝ)+1) cmp
    have pp' : (0:ℝ) < p := by exact_mod_cast pp
    rw [Real.log_mul (by norm_num) pp'.ne'] at lp
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    dsimp [Y]; push_cast
    have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 30)
    nlinarith only [lp,logup,uk,a,mul_le_mul_of_nonneg_left uk (show 0 ≤ 256*((s:ℝ)+1) by positivity),sr]
  · have lpos : 0 < log p := by linarith
    have cmp : (s:ℝ)+1 ≤ 2*log p := by linarith
    have r := Real.log_le_log (by positivity : 0 < (s:ℝ)+1) cmp
    rw [Real.log_mul (by norm_num) lpos.ne'] at r
    have b : log (2048:ℝ)=11*log 2 := by rw [show (2048:ℝ)=2^11 by norm_num,Real.log_pow];norm_num
    dsimp [Y]; push_cast
    rw [Real.log_mul (by norm_num) (by positivity),b]
    linarith [Real.log_nonneg lpp]
  · have wr : (1:ℝ) ≤ W := by exact_mod_cast one.le
    have hc' : (H:ℝ)=(2:ℝ)^128*(W:ℝ)^128 := by exact_mod_cast hc
    have l := Real.log_le_sub_one_of_pos Wpos
    have lbound : log p ≤ 512*(W:ℝ) := by linarith
    have a : ((2*H+2:ℕ):ℝ) ≤ 4*((2:ℝ)^128*(W:ℝ)^128) := by
      push_cast; rw [←hc']
      have h : (1:ℝ) ≤ H := by exact_mod_cast one.le.trans wh
      linarith
    have powu : (W:ℝ) ≤ (W:ℝ)^48 := by simpa using pow_le_pow_right₀ wr (by decide : 1 ≤ 48)
    have b : (W:ℝ)+1+2*(W:ℝ)^48 ≤ 4*(W:ℝ)^48 := by linarith
    have c := pow_le_pow_left₀ (by linarith : 0 ≤ log p) lbound 2
    have t := mul_le_mul (mul_le_mul a b (by positivity) (by positivity)) c (sq_nonneg _) (by positivity)
    have le : (W:ℝ)^178 ≤ p := (pow_le_pow_right₀ wr (by decide : 178 ≤ 256)).trans hlo
    apply t.trans
    calc _ = (2:ℝ)^150*(W:ℝ)^178 := by ring
         _ ≤ (2:ℝ)^160*p := by gcongr <;> norm_num

end A337121Sieve
