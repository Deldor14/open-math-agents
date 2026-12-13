import Coordinates
open OMA.S_mo_435078
open scoped RealInnerProductSpace
noncomputable section
namespace Caps

def A' := point 0 (-1) p
def C := point p 0 1

lemma A_vertex : A ∈ vertices :=
  ⟨1,1,Or.inl rfl,Or.inl rfl,Or.inl (by simp [A,p])⟩
lemma A'_vertex : A' ∈ vertices :=
  ⟨-1,1,Or.inr rfl,Or.inl rfl,Or.inl (by simp [A',p])⟩
lemma C_vertex : C ∈ vertices :=
  ⟨1,1,Or.inl rfl,Or.inl rfl,Or.inr (Or.inl (by simp [C,p]))⟩
lemma A_center : radial A ∈ centers := Or.inl ⟨A,A_vertex,rfl⟩
lemma radial_norm {u : Space} (hu : 0 < ‖u‖) : ‖radial u‖ = 1 := by
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hu),inv_mul_cancel₀ hu.ne']

lemma F_center : radial F ∈ centers := by
  refine Or.inr ⟨A,A_vertex,A',A'_vertex,C,C_vertex,?_,?_,?_,?_⟩
  · rw [dist_eq_norm]
    have := norm_sub_sq_real A A'
    simp only [A,A',square,point_dot] at this
    unfold A A'
    nlinarith [norm_nonneg (point 0 1 p - point 0 (-1) p)]
  · rw [dist_eq_norm]
    have := norm_sub_sq_real A' C
    simp only [A',C,square,point_dot] at this
    unfold A' C
    nlinarith [golden,norm_nonneg (point 0 (-1) p - point p 0 1)]
  · rw [dist_eq_norm]
    have := norm_sub_sq_real C A
    simp only [C,A,square,point_dot] at this
    unfold C A
    nlinarith [golden,norm_nonneg (point p 0 1 - point 0 1 p)]
  · have eq : A + A' + C = (p+1) • F := by
      apply coord <;> simp [A,A',C,F] <;> nlinarith [golden]
    have hp : 0 < p+1 := by linarith [p_pos]
    rw [eq,radial,radial,norm_smul,Real.norm_eq_abs,abs_of_pos hp,smul_smul,
      mul_inv_rev, mul_assoc,inv_mul_cancel₀ hp.ne',mul_one]

def sites := {y ∈ centers | ‖y‖ = 1}
lemma A_site : radial A ∈ sites := ⟨A_center,radial_norm (by rw [A_len];exact N_pos)⟩
lemma F_site : radial F ∈ sites := ⟨F_center,radial_norm (by rw [F_len];exact R_pos)⟩

lemma finite_vertices : vertices.Finite := by
  let T : Set ℝ := {1,-1}
  have ft : T.Finite := (Set.finite_singleton _).insert _
  let f := fun z : ℝ × ℝ => point 0 z.1 (z.2*p)
  let g := fun z : ℝ × ℝ => point (z.2*p) 0 z.1
  let j := fun z : ℝ × ℝ => point z.1 (z.2*p) 0
  have P := ft.prod ft
  apply ((P.image f).union ((P.image g).union (P.image j))).subset
  rintro v ⟨a,b,ha,hb,e|e|e⟩
  · exact Or.inl ⟨(a,b),⟨ha,hb⟩,e.symm⟩
  · exact Or.inr (Or.inl ⟨(a,b),⟨ha,hb⟩,e.symm⟩)
  · exact Or.inr (Or.inr ⟨(a,b),⟨ha,hb⟩,e.symm⟩)

lemma finite_sites : sites.Finite := by
  have f := finite_vertices
  apply ((f.image radial).union (((f.prod f).prod f).image
    (fun z => radial (z.1.1 + z.1.2 + z.2)))).subset
  rintro y ⟨h,_⟩
  rcases h with hy | ⟨a,ha,b,hb,c,hc,_,_,_,rfl⟩
  · exact Or.inl hy
  · exact Or.inr ⟨((a,b),c),⟨⟨ha,hb⟩,hc⟩,rfl⟩
end Caps
