import OMAStatements.S_oeis_a110312

/-
A compactness principle for simultaneous covers. Record both directions
of the isometries to make invertibility a closed condition in the topology
of pointwise convergence.
-/

namespace OMA.MotionCompact
open OMA.S_oeis_a110312 Set Filter Topology Metric
open scoped Classical
noncomputable section

abbrev Track := Fin 2 → Bool → P → P

def compatible (f : Track) : Prop :=
  ∀ (j : Fin 2) (x y : P), dist (f j false x) y = dist x (f j true y)

def bound (M : ℝ) : Set Track :=
  univ.pi (fun _ => univ.pi (fun _ => univ.pi (fun x : P => closedBall (0:P) (dist x 0+M))))

theorem compact (M : ℝ) : IsCompact (bound M ∩ {f | compatible f}) := by
  have box : IsCompact (bound M) := isCompact_univ_pi fun _ =>
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  apply box.inter_right
  unfold compatible
  simp only [setOf_forall]
  apply isClosed_iInter; intro j
  apply isClosed_iInter; intro x
  apply isClosed_iInter; intro y
  exact isClosed_eq (by fun_prop) (by fun_prop)

def realize (f : Track) (h : compatible f) (j : Fin 2) : P ≃ᵢ P where
  toFun := f j false
  invFun := f j true
  left_inv := by
    intro x; exact (dist_eq_zero.mp ((h j x (f j false x)).symm.trans (dist_self _))).symm
  right_inv := by
    intro y; exact dist_eq_zero.mp ((h j (f j true y) y).trans (dist_self _))
  isometry_toFun := Isometry.of_dist_eq (by
    intro x y
    have e := (dist_eq_zero.mp ((h j y (f j false y)).symm.trans (dist_self _))).symm
    rw [h,e])

def record (g : Fin 2 → P ≃ᵢ P) : Track :=
  fun j b => if b then (g j).symm else g j

theorem recorded {g : Fin 2 → P ≃ᵢ P} {M : ℝ} (h : ∀ j, dist (g j 0) 0 ≤ M) :
    record g ∈ bound M ∩ {f | compatible f} := by
  constructor
  · intro j _ b _ x _
    apply mem_closedBall.mpr
    cases b
    · change dist (g j x) 0 ≤ dist x 0+M
      have hh := dist_triangle (g j x) (g j 0) 0
      rw [(g j).dist_eq] at hh
      exact hh.trans (add_le_add_right (h j) _)
    · change dist ((g j).symm x) 0 ≤ dist x 0+M
      rw [←(g j).dist_eq,(g j).apply_symm_apply]
      linarith only [h j,dist_triangle_right x (g j 0) (0:P)]
  · intro j x y
    change dist (g j x) y=dist x ((g j).symm y)
    rw [←(g j).dist_eq x ((g j).symm y),(g j).apply_symm_apply]

def figure (A B : Set P) (b : Bool) : Set P := if b then B else A

/-- Each test fixes a direction, an open disk and the predicted locations
of its centre up to a tolerance equal to its radius. -/
structure Test (A B : Set P) where
  side : Bool
  point : P
  radius : ℝ
  pos : 0 < radius
  centers : Fin 2 → P
  inside : ball point radius ⊆ figure A B side
  outside : ∀ j, ball (centers j) (2*radius) ⊆ (figure A B (!side))ᶜ

variable {A B : Set P}

def Test.accepts (u : Test A B) :=
  {f : Track | ∀ j, f j u.side u.point ∈ ball (u.centers j) u.radius}

theorem Test.openSet (u : Test A B) : IsOpen u.accepts := by
  unfold Test.accepts
  simp only [setOf_forall]
  apply isOpen_iInter_of_finite; intro j
  exact isOpen_ball.preimage (show Continuous (fun f : Track => f j u.side u.point) by fun_prop)

theorem found {f : Track} (h : compatible f) (b : Bool)
    (regular : figure A B b ⊆ closure (interior (figure A B b)))
    (closed : IsClosed (figure A B (!b)))
    (p : P) (hp : p ∈ figure A B b)
    (no : ∀ j, f j b p ∉ figure A B (!b)) : ∃ u : Test A B, f ∈ u.accepts := by
  have cont (j) : Continuous (f j b) := by
    cases b
    · exact (realize f h j).continuous
    · exact (realize f h j).symm.continuous
  have near : ∀ᶠ q in 𝓝 p, ∀ j, f j b q ∉ figure A B (!b) := by
    apply Filter.eventually_all.mpr; intro j
    exact ((cont j).tendsto p).eventually (closed.isOpen_compl.mem_nhds (no j))
  obtain ⟨q,hq,out⟩ := ((mem_closure_iff_frequently.mp (regular hp)).and_eventually near).exists
  obtain ⟨r,hr,inr⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq)
  have miss (j) : ∃ t > (0:ℝ), ball (f j b q) t ⊆ (figure A B (!b))ᶜ :=
    Metric.mem_nhds_iff.mp (closed.isOpen_compl.mem_nhds (out j))
  choose t pos sub using miss
  let d := min r (min (t 0) (t 1)/2)
  have hd : 0 < d := lt_min hr (half_pos (lt_min (pos 0) (pos 1)))
  have le (j : Fin 2) : 2*d ≤ t j := by
    have h1 : d ≤ min (t 0) (t 1)/2 := min_le_right _ _
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · linarith only [h1,min_le_left (t 0) (t 1)]
    · linarith only [h1,min_le_right (t 0) (t 1)]
  refine ⟨⟨b,q,d,hd,fun j => f j b q,(ball_subset_ball (min_le_left _ _)).trans inr,
    fun j => (ball_subset_ball (le j)).trans (sub j)⟩,?_⟩
  exact fun _ => mem_ball_self hd

theorem lowerBound (F : Finset (Test A B)) : ∃ r > (0:ℝ), ∀ u ∈ F, r ≤ u.radius := by
  induction F using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | @insert u F _ ih =>
    obtain ⟨r,hr,le⟩ := ih
    refine ⟨min r u.radius,lt_min hr u.pos,?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|h
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (le t h)

theorem finiteTests (ca : IsClosed A) (cb : IsClosed B)
    (ra : A ⊆ closure (interior A)) (rb : B ⊆ closure (interior B))
    (miss : ∀ g : Fin 2 → P ≃ᵢ P, (∃ x ∈ A, ∀ j, g j x ∉ B) ∨ (∃ y ∈ B, ∀ j, (g j).symm y ∉ A))
    (M : ℝ) :
    ∃ (F : Finset (Test A B)) (r : ℝ), 0<r ∧ ∀ g : Fin 2 → P ≃ᵢ P,
      (∀ j, dist (g j 0) 0 ≤ M) → ∃ u ∈ F, r ≤ u.radius ∧ record g ∈ u.accepts := by
  have cover : bound M ∩ {f | compatible f} ⊆ ⋃ u : Test A B, u.accepts := by
    intro f hf
    apply mem_iUnion.mpr
    rcases miss (realize f hf.2) with ⟨x,hx,no⟩|⟨y,hy,no⟩
    · exact found hf.2 false ra cb x hx no
    · exact found hf.2 true rb ca y hy no
  obtain ⟨F,coverF⟩ := (compact M).elim_finite_subcover _ Test.openSet cover
  obtain ⟨r,hr,lo⟩ := lowerBound F
  refine ⟨F,r,hr,?_⟩
  intro g hg
  obtain ⟨u,hu⟩ := mem_iUnion.mp (coverF (recorded hg))
  obtain ⟨mem,hit⟩ := mem_iUnion.mp hu
  exact ⟨u,mem,lo u mem,hit⟩

#print axioms finiteTests
end
end OMA.MotionCompact
