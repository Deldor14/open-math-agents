import Coordinates
open OMA.S_mo_435078
open scoped RealInnerProductSpace
noncomputable section
namespace Caps

def covers (v x : Space) := K*‖x‖ ≤ ⟪x,radial v⟫

lemma closeEnough {x v : Space} (h : p/R*‖x‖ ≤ ⟪x,v⟫/‖v‖) : covers v x := by
  refine (mul_le_mul_of_nonneg_right K_le (norm_nonneg x)).trans ?_
  rw [radial,real_inner_smul_right,←div_eq_inv_mul]
  exact h

lemma threshold : p/R ≤ 1 := by
  apply (div_le_iff₀ R_pos).mpr
  nlinarith [R_pos,R_sq,golden,p_bounds.2]

lemma self {v : Space} (h : 0 < ‖v‖) : covers v v := by
  apply closeEnough
  rw [real_inner_self_eq_norm_sq,sq,mul_div_cancel_right₀ _ h.ne']
  exact mul_le_of_le_one_left h.le threshold

lemma axis : covers F M := by
  apply closeEnough
  rw [M_len,F_len,mul_one]
  simp [M,F,point_dot]

lemma critical : covers A H ∧ covers F H := by
  have pos : 0 < ‖H‖ := by linarith [H_len]
  have h : K*‖H‖ = p/R := div_mul_cancel₀ _ pos.ne'
  constructor
  · rw [covers,h,radial,real_inner_smul_right,A_len,←div_eq_inv_mul]
    apply le_of_eq
    rw [div_eq_div_iff R_pos.ne' N_pos.ne']
    unfold H A
    rw [point_dot,t]
    field_simp [R_pos.ne']
    ring
  · rw [covers,h,radial,real_inner_smul_right,F_len,←div_eq_inv_mul]
    simp [F,H,point_dot]

lemma cross : ⟪A,F⟫ = p+1 := by
  unfold A F
  rw [point_dot]
  nlinarith [golden]
lemma diagonal : ‖A+F‖^2 = 3*p+7 := by
  rw [norm_add_sq_real,A_len,F_len,cross,N_sq,R_sq]
  ring
lemma scale_diag : (p*‖A+F‖)^2 = 13*p+10 := by
  rw [mul_pow,diagonal,golden]
  nlinarith [golden]

lemma gateA : covers A (A+F) := by
  apply closeEnough
  rw [div_mul_eq_mul_div,A_len,inner_add_left,real_inner_self_eq_norm_sq,A_len,
    N_sq,real_inner_comm A F,cross,div_le_div_iff₀ R_pos N_pos]
  have h1 : (p*‖A+F‖*N)^2 = 49*p+33 := by
    rw [mul_pow,scale_diag,N_sq]
    nlinarith [golden]
  have h2 : ((p+2+(p+1))*R)^2 = 48*p+39 := by
    rw [mul_pow,R_sq]
    nlinarith [golden]
  have hp := p_pos
  have hr := R_pos
  apply le_of_sq_le_sq _ (by positivity)
  rw [h1,h2]
  linarith [p_bounds.2]

lemma gateF : covers F (A+F) := by
  apply closeEnough
  rw [div_mul_eq_mul_div,F_len,inner_add_left,real_inner_self_eq_norm_sq,F_len,R_sq,cross]
  apply div_le_div_of_nonneg_right _ R_pos.le
  apply le_of_sq_le_sq _ (by linarith [p_pos])
  rw [scale_diag]
  nlinarith [golden,p_bounds.2]
end Caps
