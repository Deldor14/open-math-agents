import OMAReductions.R_mo_460882_R1

/-!
Credit: @Deldor14. Take a cluster point of the pairs (f, f⁻¹)
in the pointwise topology. The mixed distance identity passes to
the limit without requiring continuity of composition in this topology.
-/
open OMA.S_mo_460882 MeasureTheory Metric Filter Topology

theorem OMA.solution : OMA.R_mo_460882_R1.H2 := by
  intro P hp C hc approx
  obtain ⟨p,hp⟩ := hp
  obtain ⟨R,hR⟩ := hc.isBounded.subset_closedBall 0
  let e (i : ℕ) : ℝ := 1 / (i + 1 : ℝ)
  have he (i : ℕ) : 0 < e i := by unfold e; positivity
  choose f hit using fun i => approx (e i) (he i)
  have hC : C.Nonempty := by
    obtain ⟨c,mem,_⟩ := hit 0 p hp
    exact ⟨c,mem⟩
  let M := dist 0 p + 1 + R
  have bound (i : ℕ) : dist (f i 0) 0 ≤ M := by
    obtain ⟨c,hc',h⟩ := hit i p hp
    have d : dist c 0 ≤ R := mem_closedBall.mp (hR hc')
    have h1 : e i ≤ 1 := by
      unfold e
      rw [div_le_iff₀ (by positivity)]
      simp
    have h2 := dist_triangle (f i 0) (f i p) 0
    rw [(f i).dist_eq] at h2
    unfold M
    linarith [dist_triangle (f i p) c 0]
  let q (i : ℕ) (x : P2) := (f i x, (f i).symm x)
  let K := {u : P2 → P2 × P2 | ∀ x, u x ∈ closedBall 0 (dist x 0 + M)}
  have compact : IsCompact K := isCompact_pi_infinite fun x => isCompact_closedBall _ _
  have mem (i : ℕ) : q i ∈ K := by
    intro x
    rw [mem_closedBall, Prod.dist_eq]
    change max (dist (f i x) 0) (dist ((f i).symm x) 0) ≤ _
    apply max_le
    · have h := dist_triangle (f i x) (f i 0) 0
      rw [(f i).dist_eq] at h
      exact h.trans (add_le_add_right (bound i) _)
    · rw [← (f i).dist_eq, IsometryEquiv.apply_symm_apply]
      exact (dist_triangle x 0 (f i 0)).trans
        (add_le_add_right (by rw [dist_comm]; exact bound i) _)
  obtain ⟨u,_,cl⟩ := compact.exists_clusterPt (f := map q atTop)
    (le_principal_iff.mpr (eventually_map.mpr (Eventually.of_forall mem)))
  have cluster : MapClusterPt u atTop q := cl
  have passes {S : Set (P2 → P2 × P2)} (closed : IsClosed S)
      (ev : ∀ᶠ i in atTop, q i ∈ S) : u ∈ S := by
    by_contra hn
    have freq : ∃ᶠ i in atTop, q i ∈ Sᶜ :=
      cluster.frequently (closed.isOpen_compl.mem_nhds hn)
    exact freq (ev.mono fun _ hi hcpl => hcpl hi)
  have mix (x y : P2) : dist (u x).1 y = dist x (u y).2 := by
    apply passes (S := {w | dist (w x).1 y = dist x (w y).2})
      (isClosed_eq ((continuous_apply x).fst.dist continuous_const)
        (continuous_const.dist (continuous_apply y).snd))
    filter_upwards with i
    change dist (f i x) y = dist x ((f i).symm y)
    rw [← (f i).dist_eq x, IsometryEquiv.apply_symm_apply]
  have left (x : P2) : (u (u x).1).2 = x :=
    (dist_eq_zero.mp (by rw [← mix x (u x).1,dist_self] :
      dist x (u (u x).1).2 = 0)).symm
  have right (y : P2) : (u (u y).2).1 = y :=
    dist_eq_zero.mp (by rw [mix (u y).2 y,dist_self])
  let g : P2 ≃ᵢ P2 :=
    { toFun := fun x => (u x).1
      invFun := fun y => (u y).2
      left_inv := left
      right_inv := right
      isometry_toFun := Isometry.of_dist_eq (fun x y => by
        change dist (u x).1 (u y).1 = dist x y
        rw [mix, left]) }
  refine ⟨g,fun a ha => (hc.isClosed.mem_iff_infDist_zero hC).mpr ?_⟩
  apply le_antisymm _ infDist_nonneg
  apply le_of_forall_pos_le_add
  intro δ hδ
  rw [zero_add]
  change infDist (u a).1 C ≤ δ
  apply passes (S := {w | infDist (w a).1 C ≤ δ})
    (isClosed_le ((continuous_infDist_pt C).comp (continuous_apply a).fst) continuous_const)
  have lim : Tendsto e atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [lim.eventually (gt_mem_nhds hδ)] with i hi
  obtain ⟨c,memC,d⟩ := hit i a ha
  exact (infDist_le_dist_of_mem memC).trans (d.trans (le_of_lt hi))
