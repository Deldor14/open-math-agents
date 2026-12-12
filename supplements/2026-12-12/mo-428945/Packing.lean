import Rigidity
import Guard
open OMA.S_mo_428945 Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Six
open Classical
variable {S D : Finset Space} {a b c x y w : Space}


theorem packing : PackingRigidity := by
  intro n c hn h few
  let x := fun i => (1/2 : ℝ) • c i
  let S := univ.image x
  have scale (i j) : ‖x i - x j‖ = (1/2:ℝ) * dist (c i) (c j) := by
    unfold x
    rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2),
      dist_eq_norm]
  have sep (i j) (ne : i ≠ j) : 1 ≤ ‖x i - x j‖ := by
    rw [scale]
    linarith [h.2.1 i j ne]
  have inj : Function.Injective x := by
    intro i j e
    by_contra ne
    have r := sep i j ne
    rw [e,sub_self,norm_zero] at r
    linarith
  have mem (i j) : j ∈ neighbors c (fun _ => 1) i ↔ ‖x j - x i‖ = 1 := by
    simp only [neighbors,mem_filter,mem_univ,true_and,scale,dist_comm (c j) (c i)]
    constructor
    · rintro ⟨_,u⟩
      linarith
    · intro u
      refine ⟨?_,by linarith⟩
      intro eq
      rw [eq,dist_self] at u
      linarith
  have cover (i j) (e : ‖x j - x i‖ = 1) : x j - x i ∈ directions c := by
    exact mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨j,(mem i j).mpr e,smul_sub _ _ _⟩⟩
  have norm (v) (hv : v ∈ directions c) : ‖v‖ = 1 := by
    obtain ⟨i,_,h1⟩ := mem_biUnion.mp hv
    obtain ⟨j,h2,rfl⟩ := mem_image.mp h1
    rw [smul_sub]
    exact (mem i j).mp h2
  refine rigidity S (directions c) ⟨⟨x ⟨0,hn⟩,mem_image_of_mem _ (mem_univ _)⟩,
    ?_,norm,?_,?_,few,?_⟩
  · intro u hu v hv ne
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact sep i j (fun e => ne (congrArg x e))
  · intro v hv
    obtain ⟨i,_,h1⟩ := mem_biUnion.mp hv
    obtain ⟨j,h2,rfl⟩ := mem_image.mp h1
    rw [smul_sub,neg_sub]
    exact cover j i (by rw [norm_sub_rev];exact (mem i j).mp h2)
  · intro u hu v hv t
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact cover j i t
  · intro u hu
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    rw [←h.2.2 i]
    apply card_le_card_of_injOn (fun j => x j - x i)
    · intro j hj
      refine mem_move.mpr ⟨cover i j ((mem i j).mp hj),?_⟩
      rw [add_sub_cancel]
      exact mem_image_of_mem _ (mem_univ _)
    · intro j _ k _ e
      exact inj (sub_left_inj.mp e)
end Six
#oma_guard proof Six.packing Six.PackingRigidity
#print axioms Six.packing
