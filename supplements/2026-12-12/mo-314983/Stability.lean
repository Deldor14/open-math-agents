import OMAStatements.S_mo_314983
open OMA.S_mo_314983 Filter Set
open scoped Topology
namespace OnePlane
abbrev Config (ι : Type*) := ι → Plane

noncomputable def interp (a b : Plane) (t : ℝ) : Plane := (1-t) • a + t • b

theorem meet_closed {ι : Type*} (i j k l : ι) :
    IsClosed {p : Config ι | (segment ℝ (p i) (p j) ∩ segment ℝ (p k) (p l)).Nonempty} := by
  let A (z : (ι → Plane) × (unitInterval × unitInterval)) := interp (z.1 i) (z.1 j) z.2.1
  let B (z : (ι → Plane) × (unitInterval × unitInterval)) := interp (z.1 k) (z.1 l) z.2.2
  have ha : Continuous A := by unfold A interp; fun_prop
  have hb : Continuous B := by unfold B interp; fun_prop
  have h := isClosedMap_fst_of_compactSpace _ (isClosed_eq ha hb)
  convert h using 1
  ext p
  constructor
  · rintro ⟨x,hx,hy⟩
    rw [segment_eq_image] at hx hy
    obtain ⟨t,ht,et⟩ := hx
    obtain ⟨u,hu,eu⟩ := hy
    exact ⟨(p,⟨t,ht⟩,⟨u,hu⟩),et.trans eu.symm,rfl⟩
  · rintro ⟨⟨p,t,u⟩,h,rfl⟩
    refine ⟨interp (p i) (p j) t,?_,?_⟩
    · rw [segment_eq_image]; exact ⟨t,t.2,rfl⟩
    · rw [segment_eq_image]; exact ⟨u,u.2,Eq.symm h⟩

/-- All disjoint closed segment pairs in the configuration stay disjoint simultaneously. -/
theorem stable {ι : Type*} [Finite ι] (p : Config ι) :
    ∀ᶠ q in 𝓝 p, ∀ i j k l, Disjoint (segment ℝ (p i) (p j)) (segment ℝ (p k) (p l)) →
      Disjoint (segment ℝ (q i) (q j)) (segment ℝ (q k) (q l)) := by
  apply eventually_all.mpr; intro i
  apply eventually_all.mpr; intro j
  apply eventually_all.mpr; intro k
  apply eventually_all.mpr; intro l
  by_cases h : Disjoint (segment ℝ (p i) (p j)) (segment ℝ (p k) (p l))
  · have hh := (meet_closed i j k l).isOpen_compl.mem_nhds (x:=p)
    have conv (q : Config ι) : ¬ (segment ℝ (q i) (q j) ∩ segment ℝ (q k) (q l)).Nonempty ↔
        Disjoint (segment ℝ (q i) (q j)) (segment ℝ (q k) (q l)) := by
      rw [Set.disjoint_iff_inter_eq_empty, Set.not_nonempty_iff_eq_empty]
    filter_upwards [hh ((conv p).mpr h)] with q hq
    exact fun _ => (conv q).mp hq
  · exact Eventually.of_forall fun _ h' => (h h').elim
end OnePlane
