import UniformGap

/- For an equal-area square, every three-set rearrangement of a regular polygon
other than a square contains a disk in each piece. Its radius is independent
of both the pieces and all three motions, even with arbitrary overlap. -/
namespace OMA.PolygonGap
open OMA.S_oeis_a110312 OMA.MotionCompact OMA.TwoWitness Set Metric MeasureTheory
open scoped Classical
noncomputable section

private theorem full {S : Set P} (cv : Convex ℝ S) (hc : IsClosed S)
    (pos : volume S ≠ 0) : S ⊆ closure (interior S) := by
  have hi : (interior S).Nonempty := by
    by_contra empty
    have e := Set.not_nonempty_iff_eq_empty.mp empty
    have bd := cv.addHaar_frontier (volume : Measure P)
    rw [frontier, hc.closure_eq, e, diff_empty] at bd
    exact pos bd
  rw [cv.closure_interior_eq_closure_of_nonempty_interior hi, hc.closure_eq]

theorem polygonGap {n : ℕ} (hn : n=3 ∨ 5 ≤ n) {s : ℝ} (hs : 0<s)
    (area : volume (regularPolygon n)=volume (square s)) :
    ∃ r > (0:ℝ), ∀ g : Fin 2 → P ≃ᵢ P, ∃ (b : Bool) (p : P),
      ball p r ⊆ figure (regularPolygon n) (square s) b ∧
      ∀ x ∈ ball p r, ∀ j, record g j b x ∉ figure (regularPolygon n) (square s) (!b) := by
  have cc : Convex ℝ (square s) := by
    have h (i : Fin 2) : IsLinearMap ℝ (fun x : P => x i) :=
      ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    exact (convex_halfSpace_ge (h 0) 0).inter ((convex_halfSpace_le (h 0) s).inter
      ((convex_halfSpace_ge (h 1) 0).inter (convex_halfSpace_le (h 1) s)))
  have pos : volume (square s) ≠ 0 := by
    rw [volumeSquare]; exact pow_ne_zero _ (ENNReal.ofReal_ne_zero_iff.mpr hs)
  apply uniformGap (poly_closed n) (target_closed s)
    (full (convex_convexHull _ _) (poly_closed n) (area.trans_ne pos))
    (full cc (target_closed s) pos) (OMA.Opposite.missedPoint hn hs area) (2*s+1) (by linarith)
  · apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩
    change dist (vertex n _) 0 ≤ 2*s+1
    rw [vertex_dist]; linarith
  · intro x hx
    obtain ⟨l,u,v,w⟩ := hx
    change dist x 0 ≤ 2*s+1
    have d := dist_sq x (0:P)
    simp only [PiLp.zero_apply, sub_zero] at d
    nlinarith [sq_nonneg (dist x 0-(2*s+1)), dist_nonneg (x:=x) (y:=0),
      mul_nonneg (sub_nonneg.mpr u) (add_nonneg l hs.le),
      mul_nonneg (sub_nonneg.mpr w) (add_nonneg v hs.le)]

theorem threePieceDisk {n : ℕ} (hn : n=3 ∨ 5 ≤ n) {s : ℝ} (hs : 0<s)
    (area : volume (regularPolygon n)=volume (square s)) :
    ∃ r > (0:ℝ), ∀ (C : Fin 3 → Set P) (g : Fin 3 → P ≃ᵢ P),
      (⋃ i, C i) = regularPolygon n → (⋃ i, g i '' C i) = square s →
      ∀ i, ∃ x : P, ball x r ⊆ C i := by
  obtain ⟨r,pos,gap⟩ := polygonGap hn hs area
  refine ⟨r,pos,?_⟩
  intro C g src dst i
  let f := i.succAbove
  have rest (j : Fin 3) (ne : j ≠ i) : ∃ k : Fin 2, f k=j :=
    Fin.exists_succAbove_eq ne
  obtain ⟨b,p,inside,away⟩ := gap (fun k => g (f k))
  cases b
  · refine ⟨p,?_⟩
    intro x hx
    obtain ⟨j,hj⟩ := mem_iUnion.mp (src.symm ▸ inside hx : x ∈ ⋃ j,C j)
    by_cases eq : j=i
    · simpa [eq] using hj
    · obtain ⟨k,rfl⟩ := rest j eq
      exact False.elim (away x hx k (dst ▸ mem_iUnion.mpr ⟨_,⟨x,hj,rfl⟩⟩))
  · refine ⟨(g i).symm p,?_⟩
    intro x hx
    have mem : g i x ∈ ball p r := by
      change x ∈ (g i) ⁻¹' ball p r
      rwa [(g i).preimage_ball]
    obtain ⟨j,y,hy,eq⟩ := mem_iUnion.mp (dst.symm ▸ inside mem : g i x ∈ ⋃ j,g j '' C j)
    by_cases same : j=i
    · subst j; rwa [(g i).injective eq] at hy
    · obtain ⟨k,rfl⟩ := rest j same
      apply False.elim
      apply away _ mem k
      change (g (f k)).symm (g i x) ∈ regularPolygon n
      rw [←eq,(g (f k)).symm_apply_apply,←src]
      exact mem_iUnion.mpr ⟨_,hy⟩

end
end OMA.PolygonGap
#print axioms OMA.PolygonGap.threePieceDisk
