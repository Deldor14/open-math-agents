import OMAReductions.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R1

-- Credit: @Deldor14 (Codex, gpt-6.3-astra)
-- Step opg-what-is-the-homotopy-type-of-the-group-of-diffeomorphisms-of-the-4-sphere.R1.H2 of the reduction by @zxcipo753.

open OMA.S_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere
open scoped ContDiff

namespace DiskComposition

noncomputable section

abbrev D := RelativeDiffeomorphism

def product (a b : D) : D where
  equiv := b.equiv.trans a.equiv
  smooth := a.smooth.comp b.smooth
  smoothInverse := b.smoothInverse.comp a.smoothInverse
  fixesCollar := by
    obtain ⟨r, hr, hr', ha⟩ := a.fixesCollar
    obtain ⟨s, hs, hs', hb⟩ := b.fixesCollar
    refine ⟨max r s, lt_of_lt_of_le hr (le_max_left _ _), max_lt hr' hs', fun x hx => ?_⟩
    change a.equiv (b.equiv x) = x
    rw [hb x ((le_max_right _ _).trans hx), ha x ((le_max_left _ _).trans hx)]

lemma maps_disk (b : D) (x : Disk) : b.equiv x ∈ Metric.closedBall (0 : Space) 1 := by
  obtain ⟨s, _, hs, hb⟩ := b.fixesCollar
  by_contra h
  have hbig : 1 < ‖b.equiv x‖ := by simpa [Metric.mem_closedBall] using h
  have he := b.equiv.injective (hb (b.equiv x) (hs.trans hbig).le)
  exact h (by rw [he]; exact x.property)

lemma evaluation (q : Interval → D) (hq : IsContinuousFamily q) :
    Continuous (fun z : Interval × Disk => (q z.1).equiv z.2) :=
  (continuousMultilinearCurryFin0 ℝ Space Space).continuous.comp (hq 0)

/-- Continuous dependence of each Taylor coefficient on two separate families.
The ordered partition argument follows Sébastien Gouëzel, Mathlib,
Analysis/Calculus/ContDiff/FaaDiBruno.lean, proof of analyticOn_taylorComp. -/
lemma jets {A : Type} [TopologicalSpace A]
    (P Q : A → FormalMultilinearSeries ℝ Space Space)
    (hp : ∀ j, Continuous fun a => P a j)
    (hq : ∀ j, Continuous fun a => Q a j) (k : ℕ) :
    Continuous (fun a => (P a).taylorComp (Q a) k) := by
  apply continuous_finsetSum _ (fun c _ => ?_)
  let B := c.compAlongOrderedFinpartitionL ℝ Space Space Space
  change Continuous ((fun p => B p.1 p.2) ∘
    (fun a => (P a c.length, fun i => Q a (c.partSize i))))
  exact B.continuous_uncurry_of_multilinear.comp
    ((hp _).prodMk (continuous_pi (fun i => hq _)))

lemma product_continuous (p q : Interval → D)
    (hp : IsContinuousFamily p) (hq : IsContinuousFamily q) :
    IsContinuousFamily (fun z : Interval × Interval => product (p z.1) (q z.2)) := by
  intro k
  let A := (Interval × Interval) × Disk
  let right : A → Interval × Disk := fun a => (a.1.2, a.2)
  have hr : Continuous right := continuous_fst.snd.prodMk continuous_snd
  let left : A → Interval × Disk :=
    fun a => (a.1.1, ⟨(q a.1.2).equiv a.2, maps_disk _ _⟩)
  have hl : Continuous left :=
    continuous_fst.fst.prodMk (((evaluation q hq).comp hr).subtype_mk _)
  let series (f : Interval → D) (z : Interval × Disk) :=
    ftaylorSeries ℝ ((f z.1).equiv : Space → Space) (z.2 : Space)
  refine (jets (series p ∘ left) (series q ∘ right)
    (fun j => (hp j).comp hl) (fun j => (hq j).comp hr) k).congr ?_
  intro a
  exact (iteratedFDeriv_comp (x := (a.2 : Space)) (i := k) (n := ∞)
    (p a.1.1).smooth.contDiffAt (q a.1.2).smooth.contDiffAt (by exact_mod_cast (show (k : ℕ∞) ≤ ⊤ from le_top))).symm

end
end DiskComposition

theorem OMA.solution : OMA.R_opg_what_is_the_homotopy_type_of_the_group_of_diffeomorphisms_of_the_4_sphere_R1.H2 := by
  intro p q hp hq
  exact ⟨_, DiskComposition.product_continuous p q hp hq, fun _ _ _ => rfl⟩

