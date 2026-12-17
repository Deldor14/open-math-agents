import OMAReductions.R_mo_320069_R2

/-!
Credit: @Deldor14. Unit inversion of a punctured sphere centered at
one of its points places the remaining vertices in a single affine
hyperplane. Exposed vertices there correspond to exposed edges here.
We use Mathlib's Krein–Milman and strict separation theorems.
-/
open OMA.S_mo_320069 RealInnerProductSpace EuclideanGeometry

namespace InvertedFigure
variable {d : ℕ} {u w : E d}

private theorem scale (c u w : E d) :
    ⟪c,inversion u 1 w⟫ - ⟪c,u⟫ =
      (1 / dist w u) ^ 2 * (⟪c,w⟫ - ⟪c,u⟫) := by
  rw [← inner_sub_right]
  have h : inversion u 1 w - u = (1 / dist w u) ^ 2 • (w-u) :=
    inversion_vsub_center u 1 w
  rw [h,real_inner_smul_right,inner_sub_right]

private theorem tilt (c : E d) (t : ℝ) (r : ‖w‖ = ‖u‖) (ne : w ≠ u) :
    ⟪c + (2*t) • u,w⟫ - ⟪c + (2*t) • u,u⟫ =
      dist w u ^ 2 * (⟪c,inversion u 1 w⟫ - ⟪c,u⟫ - t) := by
  have pos := dist_pos.mpr ne
  have sq : dist w u ^ 2 = 2 * (⟪u,u⟫ - ⟪u,w⟫) := by
    rw [dist_eq_norm,norm_sub_sq_real,real_inner_comm u w,real_inner_self_eq_norm_sq,r]
    ring
  rw [scale,mul_sub,← mul_assoc,← mul_pow,mul_one_div,div_self pos.ne',one_pow,one_mul,sq]
  simp only [inner_add_left,real_inner_smul_left]
  ring

private theorem from_extreme (V : Finset (E d)) (hu : u ∈ V)
    (rad : ∀ w ∈ V, ‖w‖ = ‖u‖) (w : E d) (hw : w ∈ V) (ne : w ≠ u)
    (ext : inversion u 1 w ∈
      (convexHull ℝ (inversion u 1 '' {z | z ∈ V ∧ z ≠ u})).extremePoints ℝ) :
    IsEdge V u w := by
  let S := inversion u 1 '' {z | z ∈ V ∧ z ≠ u}
  let x := inversion u 1 w
  have fin : S.Finite := (V.finite_toSet.subset (fun _ hz => hz.1)).image _
  have bad : x ∉ convexHull ℝ (S \ {x}) := by
    have exc := ((convex_convexHull ℝ S).mem_extremePoints_iff_mem_sdiff_convexHull_sdiff.mp ext).2
    exact fun h => exc (convexHull_mono (Set.sdiff_subset_sdiff_left (subset_convexHull ℝ S)) h)
  obtain ⟨f,t,below,above⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((fin.sdiff.isCompact_convexHull ℝ).isClosed) bad
  let c := (InnerProductSpace.toDual ℝ (E d)).symm f
  let k := ⟪c,x⟫ - ⟪c,u⟫
  refine ⟨hu,hw,ne.symm,c + (2*k) • u,?_,?_⟩
  · have eq := tilt c k (rad w hw) ne
    change _ = _ * (k - k) at eq
    exact (sub_eq_zero.mp (eq.trans (by ring))).symm
  · intro z hz zn zw
    have mem : inversion u 1 z ∈ S \ {x} :=
      ⟨⟨z,⟨hz,zn⟩,rfl⟩,(inversion_injective u one_ne_zero).ne zw⟩
    have lt : ⟪c,inversion u 1 z⟫ < ⟪c,x⟫ := by
      simp only [c,InnerProductSpace.toDual_symm_apply]
      exact (below _ (subset_convexHull ℝ _ mem)).trans above
    apply sub_neg.mp
    rw [tilt c k (rad z hz) zn]
    exact mul_neg_of_pos_of_neg (pow_pos (dist_pos.mpr zn) 2) (by unfold k; linarith)

end InvertedFigure

open InvertedFigure

theorem OMA.solution : OMA.R_mo_320069_R2.H1 := by
  intro d V u hu rad N sub
  let S := inversion u 1 '' {z | z ∈ V ∧ z ≠ u}
  have fin : S.Finite := (V.finite_toSet.subset (fun _ hz => hz.1)).image _
  constructor
  · intro edges
    have incl : (convexHull ℝ S).extremePoints ℝ ⊆ inversion u 1 '' N := by
      intro x hx
      obtain ⟨w,⟨hw,ne⟩,rfl⟩ := extremePoints_convexHull_subset hx
      exact ⟨w,edges _ (from_extreme V hu rad w hw ne hx),rfl⟩
    have closed := ((fin.subset (Set.image_mono sub)).isCompact_convexHull ℝ).isClosed
    have cont := closure_minimal (convexHull_mono (𝕜 := ℝ) incl) closed
    rw [closure_convexHull_extremePoints (fin.isCompact_convexHull ℝ) (convex_convexHull ℝ S)] at cont
    intro w hw ne
    exact cont (subset_convexHull ℝ S ⟨w,⟨hw,ne⟩,rfl⟩)
  · intro hull w edge
    by_contra miss
    obtain ⟨_,hw,ne,c,eq,max⟩ := edge
    let B := {z : E d | ⟪c,z⟫ < ⟪c,u⟫}
    have half : Convex ℝ B :=
      convex_halfSpace_lt ((InnerProductSpace.toDual ℝ (E d)) c).isLinear _
    have incl : inversion u 1 '' N ⊆ B := by
      rintro _ ⟨z,hz,rfl⟩
      obtain ⟨zV,zu⟩ := sub hz
      have zw : z ≠ w := fun e => miss (e ▸ hz)
      change ⟪c,inversion u 1 z⟫ < ⟪c,u⟫
      apply sub_neg.mp
      rw [scale]
      exact mul_neg_of_pos_of_neg (pow_pos (one_div_pos.mpr (dist_pos.mpr zu)) 2)
        (sub_neg.mpr (max z zV zu zw))
    have lt : ⟪c,inversion u 1 w⟫ < ⟪c,u⟫ :=
      convexHull_min incl half (hull w hw ne.symm)
    have h := sub_neg.mpr lt
    rw [scale,← eq,sub_self,mul_zero] at h
    exact (lt_irrefl _ h)
