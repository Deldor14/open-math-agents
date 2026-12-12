import MotionCompact
import SingleRegion

/- Source: Deldor14, archived two-motion analysis for OEIS A110312.
This argument removes the translation bound from the compactness test.
The radius depends on the two figures but is uniform in both motions. -/
namespace OMA.MotionCompact
open OMA.S_oeis_a110312 Set Metric
open scoped Classical
noncomputable section

theorem travel (a : P ≃ᵢ P) {x : P} {R : ℝ} (hx : dist x 0 ≤ R)
    (hy : dist (a x) 0 ≤ R) : dist (a 0) 0 ≤ 2*R := by
  calc dist (a 0) 0 ≤ dist (a 0) (a x) + dist (a x) 0 := dist_triangle _ _ _
       _ ≤ 2*R := by rw [a.dist_eq, dist_comm (0:P) x]; linarith

theorem testMiss {A B : Set P} (t : Test A B) (g : Fin 2 → P ≃ᵢ P)
    (hit : record g ∈ t.accepts) {x : P} (hx : x ∈ ball t.point t.radius) (j : Fin 2) :
    record g j t.side x ∉ figure A B (!t.side) := by
  apply t.outside j
  have iso : Isometry (record g j t.side) := by
    cases t.side <;> first | exact (g j).isometry | exact (g j).symm.isometry
  have near := mem_ball.mp (hit j)
  have step := dist_triangle (record g j t.side x) (record g j t.side t.point) (t.centers j)
  rw [iso.dist_eq] at step
  exact mem_ball.mpr (by linarith [mem_ball.mp hx])

theorem uniformGap {A B : Set P} (ca : IsClosed A) (cb : IsClosed B)
    (ra : A ⊆ closure (interior A)) (rb : B ⊆ closure (interior B))
    (miss : ∀ g : Fin 2 → P ≃ᵢ P, (∃ x ∈ A, ∀ j, g j x ∉ B) ∨ (∃ y ∈ B, ∀ j, (g j).symm y ∉ A))
    (R : ℝ) (hr : 0 ≤ R) (boundA : A ⊆ closedBall 0 R) (boundB : B ⊆ closedBall 0 R) :
    ∃ r > (0:ℝ), ∀ g : Fin 2 → P ≃ᵢ P, ∃ (b : Bool) (p : P),
      ball p r ⊆ figure A B b ∧ ∀ x ∈ ball p r, ∀ j, record g j b x ∉ figure A B (!b) := by
  obtain ⟨F,r,pos,cov⟩ := finiteTests ca cb ra rb miss (2*R)
  refine ⟨r,pos,?_⟩
  intro g
  let h (j : Fin 2) : P ≃ᵢ P := if dist (g j 0) 0 ≤ 2*R then g j else IsometryEquiv.refl P
  have bounded (j : Fin 2) : dist (h j 0) 0 ≤ 2*R := by
    by_cases small : dist (g j 0) 0 ≤ 2*R
    · simpa only [h, if_pos small] using small
    · rw [show h j = IsometryEquiv.refl P from if_neg small]
      change dist (0:P) 0 ≤ 2*R
      rw [dist_self]; linarith
  obtain ⟨t,_,le,hit⟩ := cov h bounded
  have src := (ball_subset_ball le).trans t.inside
  refine ⟨t.side,t.point,src,?_⟩
  intro x hx j new
  have old := src hx
  by_cases short : dist (g j 0) 0 ≤ 2*R
  · have eq : h j = g j := if_pos short
    have same : record h j t.side x = record g j t.side x := by simp [record,eq]
    exact testMiss t h hit (ball_subset_ball le hx) j (same.symm ▸ new)
  · apply short
    cases e : t.side
    · simp [e,figure,record] at old new
      exact travel _ (boundA old) (boundB new)
    · simp [e,figure,record] at old new
      exact travel (g j) (boundA new) (by simpa using boundB old)

end
end OMA.MotionCompact
#print axioms OMA.MotionCompact.uniformGap
