import OMAStatements.S_mo_314983
open OMA.S_mo_314983 Filter Set
open scoped Topology
namespace OnePlane
noncomputable def orient (a b c : Plane) : ℝ := (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)
def Regular {ι : Type*} (p : ι → Plane) : Prop :=
  (∀ i j, i ≠ j → p i 0 ≠ p j 0) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → orient (p i) (p j) (p k) ≠ 0

theorem Regular.injective {ι} {p : ι → Plane} (h : Regular p) : Function.Injective p := by
  intro i j e
  by_contra ne
  exact h.1 i j ne (congrArg (fun x : Plane => x 0) e)

theorem vertex_orient {a b c : Plane} (h : c ∈ openSegment ℝ a b) : orient a b c = 0 := by
  obtain ⟨s,t,_,_,hst,rfl⟩ := h
  change (b 0-a 0)*(s*a 1+t*b 1-a 1)-(b 1-a 1)*(s*a 0+t*b 0-a 0)=0
  rw [show s=1-t by linarith]; ring

theorem Regular.off {ι} {p : ι → Plane} (h : Regular p) {i j : ι} (hij : i ≠ j) (k : ι) :
    p k ∉ openSegment ℝ (p i) (p j) := by
  intro hk
  by_cases e : k=i
  · subst k; exact h.injective.ne hij ((left_mem_openSegment_iff).mp hk)
  by_cases f : k=j
  · subst k; exact h.injective.ne hij ((right_mem_openSegment_iff).mp hk)
  exact h.2 i j k hij (Ne.symm e) (Ne.symm f) (vertex_orient hk)

theorem Regular.incident {ι} {p : ι → Plane} (h : Regular p) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Disjoint (openSegment ℝ (p i) (p j)) (openSegment ℝ (p i) (p k)) := by
  rw [Set.disjoint_left]
  rintro x ⟨a,b,_,hb,hab,he⟩ ⟨c,d,_,_,hcd,hf⟩
  have eq := he.trans hf.symm
  have h0 := congrArg (fun y : Plane => y 0) eq
  have h1 := congrArg (fun y : Plane => y 1) eq
  change a * p i 0 + b * p j 0 = c * p i 0 + d * p k 0 at h0
  change a * p i 1 + b * p j 1 = c * p i 1 + d * p k 1 at h1
  apply h.2 i j k hij hik hjk
  apply (mul_eq_zero.mp (show b * orient (p i) (p j) (p k) = 0 by
    unfold orient
    rw [show a=1-b by linarith,show c=1-d by linarith] at h0 h1
    linear_combination (p k 1-p i 1)*h0 - (p k 0-p i 0)*h1)).resolve_left hb.ne'

theorem regular_open {ι} [Finite ι] {p : ι → Plane} (h : Regular p) :
    ∀ᶠ q in 𝓝 p, Regular q := by
  apply Filter.Eventually.and
  · apply eventually_all.mpr; intro i
    apply eventually_all.mpr; intro j
    by_cases ne : i≠j
    · have a : Continuous (fun q : ι → Plane => q i 0) := by fun_prop
      have b : Continuous (fun q : ι → Plane => q j 0) := by fun_prop
      filter_upwards [(isOpen_ne_fun a b).mem_nhds (h.1 i j ne)] with q hq
      exact fun _ => hq
    · exact Eventually.of_forall fun _ h' => (ne h').elim
  · apply eventually_all.mpr; intro i
    apply eventually_all.mpr; intro j
    apply eventually_all.mpr; intro k
    by_cases ne : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · have a : Continuous (fun q : ι → Plane => orient (q i) (q j) (q k)) := by unfold orient; fun_prop
      filter_upwards [(isOpen_ne_fun a continuous_const).mem_nhds (h.2 i j k ne.1 ne.2.1 ne.2.2)] with q hq
      exact fun _ _ _ => hq
    · exact Eventually.of_forall fun _ a b c => (ne ⟨a,b,c⟩).elim
theorem Regular.apart {n} {q : Fin n → Plane} (hq : Regular q)
    {i j k l : Fin n} (hij : i≠j) (hkl : k≠l) (diff : s(k,l) ≠ s(i,j))
    {x : Plane} (xe : x ∈ openSegment ℝ (q i) (q j)) (xf : x ∈ openSegment ℝ (q k) (q l)) :
    i≠k ∧ i≠l ∧ j≠k ∧ j≠l := by
  have ik : i ≠ k := by
    rintro rfl
    have jl : j ≠ l := by rintro rfl; exact diff rfl
    exact Set.disjoint_left.mp (hq.incident hij hkl jl) xe xf
  have il : i ≠ l := by
    rintro rfl
    have jk : j ≠ k := by rintro rfl; exact diff Sym2.eq_swap
    rw [openSegment_symm] at xf
    exact Set.disjoint_left.mp (hq.incident hij hkl.symm jk) xe xf
  have jk : j ≠ k := by
    rintro rfl
    have il' : i ≠ l := il
    rw [openSegment_symm] at xe
    exact Set.disjoint_left.mp (hq.incident hij.symm hkl il') xe xf
  have jl : j ≠ l := by
    rintro rfl
    rw [openSegment_symm] at xe xf
    exact Set.disjoint_left.mp (hq.incident hij.symm hkl.symm ik) xe xf
  exact ⟨ik,il,jk,jl⟩
end OnePlane
