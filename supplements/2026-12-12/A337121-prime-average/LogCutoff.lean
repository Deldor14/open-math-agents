import Mathlib
namespace A337121Sieve
open Real

theorem polylog_cutoff (U : ℕ) : ∃ D : ℝ, 0<D ∧ ∀ {p : ℕ}, 1≤log p →
    ∃ T : ℕ, 2≤T ∧ U≤T ∧ (log (8*(p:ℝ)))^56 ≤ T ∧
       log (2*(T:ℝ)) ≤ D*(1+log (log p)) := by
  let V := 2*((U:ℝ)+4)
  have vn : 1<V := by dsimp [V];linarith [Nat.cast_nonneg (α:=ℝ) U]
  let D := log V+200
  have dv := log_pos vn
  refine ⟨D,by dsimp [D];linarith,?_⟩
  intro p lp
  have pp : (0:ℝ)<p := by
    rcases Nat.eq_zero_or_pos p with rfl|hp
    · norm_num at lp
    · exact_mod_cast hp
  let L := log (8*(p:ℝ))
  have eight : log (8:ℝ)=3*log 2 := by rw [show (8:ℝ)=2^3 by norm_num,Real.log_pow];norm_num
  have eq : L=3*log 2+log p := by dsimp [L];rw [Real.log_mul (by norm_num) pp.ne',eight]
  have low : 1≤L := by linarith [Real.log_two_gt_d9]
  have high : L≤4*log p := by linarith [Real.log_two_lt_d9]
  let T := U+2+⌈L^56⌉₊
  have t2 : 2≤T := by dsimp [T];omega
  have u : U≤T := by dsimp [T];omega
  have tnn : (0:ℝ)<T := by exact_mod_cast (show 0<T by omega)
  have small := Nat.le_ceil (L^56)
  have ceil := Nat.ceil_lt_add_one (by positivity : 0≤L^56)
  have t : (T:ℝ)=(U:ℝ)+2+⌈L^56⌉₊ := by dsimp [T];push_cast;rfl
  refine ⟨T,t2,u,by change L^56≤_;rw [t];linarith [Nat.cast_nonneg (α:=ℝ) U],?_⟩
  have v := one_le_pow₀ (n:=56) low
  have cap : 2*(T:ℝ) ≤ V*L^56 := by
    rw [t];dsimp [V]
    nlinarith only [ceil,v,mul_nonneg (Nat.cast_nonneg (α:=ℝ) U) (sub_nonneg.mpr v)]
  have l := Real.log_le_log (by positivity) cap
  rw [Real.log_mul (by linarith : V≠0) (by positivity),Real.log_pow] at l
  have s := Real.log_le_log (by linarith : 0<L) high
  rw [Real.log_mul (by norm_num) (by linarith : log p≠0)] at s
  have four : log (4:ℝ)=2*log 2 := by rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow];norm_num
  norm_num at l
  dsimp [D]
  nlinarith only [l,s,four,Real.log_two_lt_d9,Real.log_nonneg lp,mul_nonneg dv.le (Real.log_nonneg lp)]

theorem log_fourth_absorb {z : ℝ} (hz : 1≤z) :
    (1+log z)^4 ≤ (24*exp 1)*z := by
  have p := Real.pow_div_factorial_le_exp (1+log z) (by linarith [Real.log_nonneg hz] : 0≤1+log z) 4
  rw [Real.exp_add,Real.exp_log (by linarith)] at p
  norm_num at p
  linarith

end A337121Sieve
