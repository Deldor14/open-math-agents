import Anchor
import TwoWitness

/-
Apply the two-motion obstruction to each pair of motions left after
omitting one of the proposed three. The omitted motion is constrained
on a nonempty open family of anchor pairs. At most two viable components
therefore remain per piece.
-/

namespace OMA.MotionFilter
open OMA.S_oeis_a110312 OMA.TwoWitness Set Filter Topology
open scoped Classical
noncomputable section

theorem spreadNear {W : P → P → Prop} (a b : P ≃ᵢ P) {x : P} {U : Set P}
    (op : IsOpen U) (near : x ∈ closure U)
    (test : ∀ᶠ p in 𝓝 x, p ∈ U → W (a p) (b p)) : spread W := by
  obtain ⟨V,sub,ov,xv⟩ := mem_nhds_iff.mp test
  exact ⟨V ∩ U,a,b,ov.inter op,mem_closure_iff.mp near V ov xv,fun _ h => sub h.1 h.2⟩

theorem forcedCore {k : ℕ} {A B : Set P} {g : Fin k → P ≃ᵢ P}
    {z : P} {R : Fin k → Set P} {i : Fin k} :
    required A B g R i ⊆ core A B g z R i := by
  intro x h away
  exact (connectedComponentIn_subset _ _ away) (subset_closure h)

variable {n : ℕ} {s : ℝ} {g : Fin 3 → P ≃ᵢ P} {R : Fin 3 → Set P}

theorem nearExclusive (sub : ∀ j, R j ⊆ initial (regularPolygon n) (square s) g j)
    {i j l : Fin 3} (ij : i≠j) (il : i≠l) (jl : j≠l)
    {x : P} (ins : g j x ∈ interior (square s)) (far : 1 < dist (g j x) (g l 0)) :
    ∀ᶠ p in 𝓝 x, exclusive (square s) g R i j p := by
  have within := ((g j).continuous.tendsto x).eventually (isOpen_interior.mem_nhds ins)
  have f : Continuous (fun p => dist (g j p) (g l 0)) := (g j).continuous.dist continuous_const
  have outside := (f.tendsto x).eventually (lt_mem_nhds far)
  have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨a,rfl⟩; exact (vertex_dist n a).le
  filter_upwards [within,outside] with p hp out
  refine ⟨hp,?_⟩
  rintro k ki kj ⟨v,hv,he⟩
  have kl : k=l := by omega
  subst k
  have d : dist v 0 ≤ 1 := disk (sub _ hv).1
  change 1 < dist (g j p) (g l 0) at out
  rw [←he,(g l).dist_eq] at out
  exact d.not_gt out

theorem threeSpread (hn : n=3 ∨ 5 ≤ n) (hs : 0<s)
    (area : MeasureTheory.volume (regularPolygon n)=MeasureTheory.volume (square s))
    (ca : regularPolygon n ⊆ closure (interior (regularPolygon n)))
    (cb : square s ⊆ closure (interior (square s)))
    (sub : ∀ j, R j ⊆ initial (regularPolygon n) (square s) g j) (z : P) (i : Fin 3) :
    spread (anchors (regularPolygon n) (square s) g z R i) := by
  let f : Fin 2 → Fin 3 := i.succAbove
  have inj : f 0≠f 1 := (by decide : ∀ t : Fin 3, t.succAbove 0 ≠ t.succAbove 1) i
  have neq : ∀ j, i ≠ f j := (by decide : ∀ t : Fin 3, ∀ j, t ≠ t.succAbove j) i
  have rest (j : Fin 3) (ji : j≠i) : ∃ k, f k=j :=
    (by decide : ∀ t j : Fin 3, j≠t → ∃ k, t.succAbove k=j) i j ji
  rcases twoWitness hn hs area (g ∘ f) with ⟨x,hx,no⟩|⟨y,hy,no⟩|⟨x,c,d⟩
  · have away : ∀ᶠ p in 𝓝 x, ∀ j, g (f j) p ∉ square s := by
      apply Filter.eventually_all.mpr; intro j
      exact ((g (f j)).continuous.tendsto x).eventually ((target_closed s).isOpen_compl.mem_nhds (no j))
    apply spreadNear (IsometryEquiv.refl P) (IsometryEquiv.refl P) isOpen_interior (ca hx)
    filter_upwards [away] with p hp
    intro mem
    refine .inl ⟨rfl,forcedCore (.inl ⟨interior_subset mem,?_⟩)⟩
    intro j ji hit
    obtain ⟨k,rfl⟩ := rest j ji
    exact hp k (sub _ hit).2
  · have away : ∀ᶠ p in 𝓝 y, ∀ j, (g (f j)).symm p ∉ regularPolygon n := by
      apply Filter.eventually_all.mpr; intro j
      exact ((g (f j)).symm.continuous.tendsto y).eventually ((poly_closed n).isOpen_compl.mem_nhds (no j))
    apply spreadNear (g i).symm (g i).symm isOpen_interior (cb hy)
    filter_upwards [away] with p hp
    intro mem
    refine .inl ⟨rfl,forcedCore (.inr ?_)⟩
    rw [(g i).apply_symm_apply]
    refine ⟨interior_subset mem,?_⟩
    rintro j ji ⟨v,hv,rfl⟩
    obtain ⟨k,rfl⟩ := rest j ji
    apply hp k
    rw [(g (f k)).symm_apply_apply]
    exact (sub _ hv).1
  · have c' := nearExclusive sub (neq 0) (neq 1) inj c.1 c.2
    have d' := nearExclusive sub (neq 1) (neq 0) inj.symm d.1 d.2
    apply spreadNear ((g (f 0)).trans (g i).symm) ((g (f 1)).trans (g i).symm)
      isOpen_univ (subset_closure (mem_univ x))
    filter_upwards [c',d'] with p cp dp
    exact fun _ => .inr ⟨_,_,p,(neq 0).symm,(neq 1).symm,inj,cp,dp,rfl,rfl⟩

#print axioms threeSpread
end
end OMA.MotionFilter
