import Targets
open OMA.S_mo_435078
open scoped RealInnerProductSpace
noncomputable section
namespace Caps

lemma golden : p^2 = p+1 := by
  unfold p
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]

lemma p_bounds : 3/2 < p ∧ p < 5/3 := by
  unfold p
  constructor <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]

lemma p_pos : 0 < p := by linarith [p_bounds.1]

lemma dot (x y : Space) : ⟪x,y⟫ = x 0*y 0+x 1*y 1+x 2*y 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ]
  ring

@[simp] lemma zero (a b c : ℝ) : point a b c 0 = a := rfl
@[simp] lemma one (a b c : ℝ) : point a b c 1 = b := rfl
@[simp] lemma two (a b c : ℝ) : point a b c 2 = c := rfl

lemma point_dot (a b c d e f : ℝ) :
    ⟪point a b c,point d e f⟫ = a*d+b*e+c*f := by simp only [dot,zero,one,two]

lemma square (a b c : ℝ) : ‖point a b c‖^2 = a^2+b^2+c^2 := by
  rw [←real_inner_self_eq_norm_sq,point_dot]
  ring

lemma coord {x y : Space} (h0 : x 0 = y 0) (h1 : x 1 = y 1) (h2 : x 2 = y 2) :
    x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma N_sq : N^2 = p+2 := Real.sq_sqrt (by linarith [p_pos])
lemma R_sq : R^2 = 3 := Real.sq_sqrt (by norm_num)
lemma R_pos : 0 < R := by unfold R; positivity
lemma N_pos : 0 < N := by unfold N; have := p_pos; positivity
lemma A_len : ‖A‖ = N := by
  unfold A
  nlinarith [N_sq,N_pos,golden,square 0 1 p,norm_nonneg (point 0 1 p)]
lemma F_len : ‖F‖ = R := by
  unfold F
  nlinarith [R_sq,R_pos,golden,square (p-1) 0 p,norm_nonneg (point (p-1) 0 p)]
lemma M_len : ‖M‖ = 1 := by
  unfold M
  nlinarith [square 0 0 1,norm_nonneg (point 0 0 1)]
lemma H_len : 1 ≤ ‖H‖ := by
  unfold H
  nlinarith [square 0 t 1,norm_nonneg (point 0 t 1),sq_nonneg t]
lemma K_pos : 0 < K := div_pos (div_pos p_pos R_pos) (by linarith [H_len])
lemma K_le : K ≤ p/R := div_le_self (div_pos p_pos R_pos).le H_len
lemma t_pos : 0 < t := by
  have e : R < N := by nlinarith [N_sq,R_sq,N_pos,R_pos,p_bounds.1]
  exact mul_pos p_pos (sub_pos.mpr ((lt_div_iff₀ R_pos).mpr (by linarith)))
lemma slope : t*p < 1 := by
  have e : N/R < 6/5 := by
    rw [div_lt_iff₀ R_pos]
    nlinarith [N_sq,R_sq,N_pos,R_pos,p_bounds.2]
  unfold t
  rw [mul_right_comm,←sq,golden]
  nlinarith [mul_pos (show 0 < p+1 by linarith [p_pos]) (sub_pos.mpr e),p_bounds.2]
end Caps
