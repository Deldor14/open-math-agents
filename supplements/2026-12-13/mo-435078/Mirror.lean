import Coordinates
open OMA.S_mo_435078
open scoped RealInnerProductSpace
noncomputable section
namespace Caps

def mir (n x : Space) := x - (⟪n,x⟫/2) • n
def stable (n : Space) := ∀ v ∈ vertices, mir n v ∈ vertices

lemma mir_dot (n x y : Space) : ⟪mir n x,y⟫ = ⟪x,mir n y⟫ := by
  simp only [mir,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
  rw [real_inner_comm n x]
  ring

lemma mir_twice (n x : Space) (hn : ⟪n,n⟫ = 4) : mir n (mir n x) = x := by
  have q : ⟪n,mir n x⟫/2 = -(⟪n,x⟫/2) := by
    rw [mir,inner_sub_right,real_inner_smul_right,hn]; ring
  rw [mir,q,neg_smul,mir]
  abel

lemma mir_norm (n x : Space) (hn : ⟪n,n⟫ = 4) : ‖mir n x‖ = ‖x‖ := by
  have r := mir_dot n x (mir n x)
  rw [mir_twice n x hn,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at r
  nlinarith [norm_nonneg x,norm_nonneg (mir n x)]

lemma mir_add (n x y : Space) : mir n (x+y) = mir n x + mir n y := by
  simp only [mir,inner_add_right,add_div,add_smul]
  abel

lemma mir_sub (n x y : Space) : mir n (x-y) = mir n x - mir n y := by
  simp only [mir,inner_sub_right,sub_div,sub_smul]
  abel

lemma mir_dist (n x y : Space) (hn : ⟪n,n⟫ = 4) : dist (mir n x) (mir n y) = dist x y := by
  rw [dist_eq_norm,←mir_sub,mir_norm n _ hn,dist_eq_norm]

lemma mir_radial (n x : Space) (hn : ⟪n,n⟫ = 4) : mir n (radial x) = radial (mir n x) := by
  rw [radial,radial,mir_norm n _ hn,mir,mir,real_inner_smul_right,smul_sub,smul_smul]
  rw [mul_div_assoc]

lemma mir_centers (n : Space) (hn : ⟪n,n⟫ = 4) (s : stable n) :
    ∀ x ∈ centers, mir n x ∈ centers := by
  rintro x (⟨v,hv,rfl⟩|⟨a,ha,b,hb,c,hc,ab,bc,ca,rfl⟩)
  · exact Or.inl ⟨_,s _ hv,(mir_radial n v hn).symm⟩
  · exact Or.inr ⟨_,s _ ha,_,s _ hb,_,s _ hc,(mir_dist n a b hn).trans ab,
      (mir_dist n b c hn).trans bc,(mir_dist n c a hn).trans ca,
      by rw [mir_radial _ _ hn,mir_add,mir_add]⟩
end Caps
