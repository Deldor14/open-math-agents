import MertensSteps
namespace Primorial
open Finset Nat Filter Real
open SmoothWindow (H hs Hpos)

private theorem telescope (N : ℕ) {δ : ℝ} (hd : 0 < δ) (m : ℕ) :
    H m - ∑ i ∈ range m, (((↑(N+1 : ℕ):ℝ)^δ)⁻¹)^(i+1) / ((i:ℝ)+1) ≤
      Real.log (E N 0)-Real.log (E N (m*δ)) + (m:ℝ)*δ*loss := by
  induction m with
  | zero => simp [H]
  | succ m ih =>
    have inc : H (m+1) = H m + ((m:ℝ)+1)⁻¹ := by
      simp only [H,harmonic_succ,Rat.cast_one,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_one]
    rw [inc,sum_range_succ,show (↑(m+1 : ℕ):ℝ)=(m:ℝ)+1 by simp]
    have pos : 0 < (m:ℝ)+1 := by positivity
    have low := V_low N (mul_pos pos hd)
    have step := increment N (show 0 ≤ (m:ℝ)*δ by positivity) hd
    rw [show (m:ℝ)*δ+δ=((m:ℝ)+1)*δ by ring] at step
    have exp : ((↑(N+1 : ℕ):ℝ)^(((m:ℝ)+1)*δ))⁻¹ = (((↑(N+1 : ℕ):ℝ)^δ)⁻¹)^(m+1) := by
      rw [inv_pow,mul_comm,Real.rpow_mul (by positivity),show (m:ℝ)+1=(↑(m+1 : ℕ):ℝ) by simp,Real.rpow_natCast]
    rw [exp] at low
    have diff : ((m:ℝ)+1)⁻¹ - (((↑(N+1 : ℕ):ℝ)^δ)⁻¹)^(m+1) / ((m:ℝ)+1) ≤
        δ*(V N (((m:ℝ)+1)*δ)+loss) := by
      rw [← one_div,← sub_div,div_le_iff₀ pos]
      linarith only [low]
    linarith only [ih,step,diff]

theorem comparison (N m : ℕ) (hn : 0 < N) (hm : 0 < m) {δ : ℝ} (hd : 0 < δ) :
    E N (m*δ) * (m:ℝ) * Real.exp eulerMascheroniConstant *
      (1-((↑(N+1 : ℕ):ℝ)^δ)⁻¹) * Real.exp (-(m:ℝ)*δ*loss) ≤ E N 0 := by
  let y := ((↑(N+1 : ℕ):ℝ)^δ)⁻¹
  have yp : 0 < y := by unfold y;positivity
  have yl : y < 1 := inv_lt_one_of_one_lt₀
    (Real.one_lt_rpow (by exact_mod_cast (show 1 < N+1 by omega)) hd)
  have series := Real.hasSum_pow_div_log_of_abs_lt_one (show |y| < 1 by rwa [abs_of_pos yp])
  have trunc := series.summable.sum_le_tsum (range m) (fun n _ => by positivity) |>.trans_eq series.tsum_eq
  have e := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' m
  rw [Real.eulerMascheroniSeq',if_neg hm.ne'] at e
  change eulerMascheroniConstant < H m - Real.log m at e
  have a := Epos N (show 0 ≤ (m:ℝ)*δ by positivity)
  have b := Epos N (le_refl (0:ℝ))
  have p := sub_pos.mpr yl
  change E N (m*δ)*m*Real.exp eulerMascheroniConstant*(1-y)*_ ≤ _
  apply (Real.log_le_log_iff (by positivity) b).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) p.ne',
    Real.log_mul (by positivity) (by positivity),Real.log_mul a.ne' (by positivity),Real.log_exp,Real.log_exp]
  have z := telescope N hd m
  change H m - ∑ i ∈ range m, y^(i+1) / ((i:ℝ)+1) ≤ _ at z
  linarith only [z,e,trunc]

theorem quantitative (N k : ℕ) (hn : 0 < N) (hk : 0 < k) :
    Real.exp eulerMascheroniConstant * ((k:ℝ)/(k+1))^2 *
      Real.exp (-(k:ℝ)*loss/Real.log (↑(N+1 : ℕ):ℝ)) * Real.log (↑(N+1 : ℕ):ℝ) ≤ E N 0 := by
  let X := (↑(N+1 : ℕ):ℝ)
  let L := Real.log X
  have xp : 1 < X := by unfold X; exact_mod_cast (show 1 < N+1 by omega)
  have lp : 0 < L := Real.log_pos xp
  have kp : 0 < (k:ℝ) := by exact_mod_cast hk
  let δ := (1/(k:ℝ))/L
  have dp : 0 < δ := by unfold δ;positivity
  have u : (↑(k^2:ℕ):ℝ)*δ=(k:ℝ)/L := by
    unfold δ
    push_cast
    field_simp
  have dsmall : 1/((k:ℝ)+1) ≤ 1 - (X^δ)⁻¹ := by
    have eq : X^δ = Real.exp (1/(k:ℝ)) := by
      rw [Real.rpow_def_of_pos (by linarith)]
      congr 1
      change L*δ=_
      unfold δ;field_simp
    rw [eq]
    have le := Real.add_one_le_exp (1/(k:ℝ))
    have inv := one_div_le_one_div_of_le (by positivity) le
    rw [one_div (Real.exp _)] at inv
    have id : 1/((k:ℝ)+1) = 1 - 1/(1/(k:ℝ)+1) := by field_simp;ring
    linarith only [inv,id]
  have eps : 1/((k:ℝ)+1) ≤ E N (k/L) / L := by
    have low := E_low N (show 0 < (k:ℝ)/L by positivity)
    have eq : X^((k:ℝ)/L) = Real.exp k := by
      rw [Real.rpow_def_of_pos (by linarith)]
      congr 1
      change L*((k:ℝ)/L)=_
      field_simp
    change 1-(X^((k:ℝ)/L))⁻¹ ≤ _ at low
    rw [eq] at low
    have inv := one_div_le_one_div_of_le (by positivity) (Real.add_one_le_exp (k:ℝ))
    rw [one_div (Real.exp _)] at inv
    have step : (k:ℝ)/((k:ℝ)+1) ≤ (k:ℝ)/L*E N (k/L) := by
      have id : (k:ℝ)/((k:ℝ)+1)=1-1/((k:ℝ)+1) := by field_simp;ring
      linarith only [low,inv,id]
    apply le_of_mul_le_mul_left _ kp
    convert! step using 1 <;> ring
  have main := comparison N (k^2) hn (by positivity) dp
  rw [neg_mul,u,neg_mul,div_mul_eq_mul_div,← neg_div,← neg_mul] at main
  have small := (le_div_iff₀ lp).mp eps
  have rest : 0 < 1-(X^δ)⁻¹ := lt_of_lt_of_le (by positivity) dsmall
  apply le_trans _ main
  calc
    _ = (1/((k:ℝ)+1)*L) * ↑(k^2:ℕ) * Real.exp eulerMascheroniConstant *
        (1/((k:ℝ)+1)) * Real.exp (-(k:ℝ)*loss/L) := by
      change Real.exp _ * ((k:ℝ)/((k:ℝ)+1))^2 * Real.exp (-(k:ℝ)*loss/L)*L=_
      push_cast;ring
    _ ≤ _ := by
      change _ ≤ E N (k/L)*↑(k^2:ℕ)*Real.exp eulerMascheroniConstant*
        (1-(X^δ)⁻¹)*Real.exp (-(k:ℝ)*loss/L)
      have ep := Epos N (show 0 ≤ (k:ℝ)/L by positivity)
      gcongr

end Primorial
#print axioms Primorial.quantitative
