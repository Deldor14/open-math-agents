import Targets
open OMA.S_mo_428945 Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Six
open Classical
variable {S D : Finset Space} {a b c x y w : Space}


def vol (u v z : Space) :=
  u 0 * (v 1*z 2 - v 2*z 1) + u 1 * (v 2*z 0 - v 0*z 2) + u 2 * (v 0*z 1 - v 1*z 0)

def gram (x y z : ℝ) := 1 - x^2 - y^2 - z^2 + 2*x*y*z

lemma dot3 (a b : Space) :
    ⟪a,b⟫ = a 0*b 0+a 1*b 1+a 2*b 2 := by
  simp [PiLp.inner_apply,Fin.sum_univ_succ]
  ring

set_option maxHeartbeats 900000 in
lemma det3 (a b c : Space) :
    vol a b c ^ 2 = ⟪a,a⟫*⟪b,b⟫*⟪c,c⟫ - ⟪a,b⟫^2*⟪c,c⟫ -
      ⟪a,c⟫^2*⟪b,b⟫ - ⟪b,c⟫^2*⟪a,a⟫ + 2*⟪a,b⟫*⟪a,c⟫*⟪b,c⟫ := by
  simp only [dot3,vol]
  ring

set_option maxHeartbeats 1500000 in
lemma plucker (a b c d e : Space) :
    vol a b c * vol a d e - vol a b d * vol a c e + vol a b e * vol a c d = 0 := by
  unfold vol
  ring

lemma vol_add (a b c d : Space) : vol a b (c+d) = vol a b c + vol a b d := by
  simp [vol]
  ring

lemma vol_neg (a b c : Space) : vol a b (-c) = -vol a b c := by
  simp [vol]
  ring

lemma hadamard (a b c : Space) (ha : ⟪a,a⟫ = 1) (hb : ⟪b,b⟫ = 1) :
    vol a b c ^ 2 ≤ (1-⟪a,b⟫^2)*⟪c,c⟫ := by
  have t := det3 a b c
  rw [ha,hb] at t
  have r : 0 ≤ 1 - ⟪a,b⟫^2 := by
    have q := real_inner_self_eq_norm_sq (a-⟪a,b⟫ • b)
    rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
      real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,ha,hb,
      real_inner_comm a b] at q
    nlinarith [sq_nonneg ‖a-⟪a,b⟫ • b‖]
  nlinarith [sq_nonneg (⟪a,c⟫ - ⟪a,b⟫ * ⟪b,c⟫),mul_nonneg r (sq_nonneg ⟪b,c⟫)]
end Six
