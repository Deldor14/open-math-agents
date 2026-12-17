import OMAReductions.R_mo_314983_R2
/-!
# Discretizing a one-plane drawing

A disjoint pair of closed segments stays disjoint under small perturbations by compactness of the
two segment parameters. A small moment-curve perturbation gives distinct horizontal coordinates and
nonzero orientations, even when some original vertices were collinear. Rational density followed by
a common positive dilation gives integer coordinates. The geometric predicates are from O’Rourke,
MathOverflow 314983. See Cardinal et al., arXiv:1209.3594, for the planar order-type setting.
-/
open OMA.S_mo_314983
namespace OnePlane
abbrev QPoint := Fin 2 → ℚ
def embed (a : QPoint) : Plane := WithLp.toLp 2 fun j => (a j : ℝ)

end OnePlane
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
open Filter Polynomial
open scoped Topology
namespace OnePlane
noncomputable def stepSize (n : ℕ) : ℝ := 1/((n:ℝ)+1)

theorem avoid_quadratic (a b c : ℝ) (hc : c ≠ 0) :
    ∀ᶠ n in atTop, a + stepSize n*b + (stepSize n)^2*c ≠ 0 := by
  let P : ℝ[X] := C a*X^2 + C b*X + C c
  have hn : P ≠ 0 := by
    intro h
    have := congrArg (eval 0) h
    simpa [P,hc] using this
  obtain ⟨M,hM⟩ := P.exists_max_root hn
  have lim : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  filter_upwards [lim.eventually_gt_atTop M] with n hn
  intro hz
  have pos : (n:ℝ)+1 ≠ 0 := by positivity
  unfold stepSize at hz
  field_simp [pos] at hz
  apply (not_le_of_gt hn) (hM _ ?_)
  simp only [IsRoot,P, eval_add,eval_mul,eval_C,eval_X,eval_pow]
  linear_combination hz

theorem avoid_linear (a b : ℝ) (hb : b ≠ 0) :
    ∀ᶠ n in atTop, a + stepSize n*b ≠ 0 := by
  filter_upwards [avoid_quadratic 0 a b hb] with n hn
  intro h
  apply hn
  linear_combination (stepSize n)*h
end OnePlane
open OMA.S_mo_314983 Filter Set
open scoped Topology
namespace OnePlane
def point (x y : ℝ) : Plane := WithLp.toLp 2 ![x,y]
@[simp] theorem point0 (x y : ℝ) : point x y 0 = x := rfl
@[simp] theorem point1 (x y : ℝ) : point x y 1 = y := rfl

noncomputable def moment {m : ℕ} (i : Fin m) : Plane := point i.val ((i.val:ℝ)^2)
noncomputable def shifted {m : ℕ} (p : Fin m → Plane) (n : ℕ) (i : Fin m) : Plane :=
  p i + stepSize n • moment i

private theorem orient_shift (p q r u v w : Plane) (s : ℝ) :
    orient (p+s•u) (q+s•v) (r+s•w) = orient p q r +
       s*((q 0-p 0)*(w 1-u 1)+(v 0-u 0)*(r 1-p 1)-
          (q 1-p 1)*(w 0-u 0)-(v 1-u 1)*(r 0-p 0)) +
       s^2*orient u v w := by
  unfold orient
  change ((q 0+s*v 0)-(p 0+s*u 0))*((r 1+s*w 1)-(p 1+s*u 1)) -
    ((q 1+s*v 1)-(p 1+s*u 1))*((r 0+s*w 0)-(p 0+s*u 0)) = _
  ring

private theorem coord_ne {m} {i j : Fin m} (h : i ≠ j) : (i.val:ℝ) ≠ j.val := by
  exact_mod_cast (show i.val ≠ j.val from fun e => h (Fin.ext e))

theorem moments_regular {m} : Regular (@moment m) := by
  refine ⟨fun _ _ h => coord_ne h,?_⟩
  intro i j k ij ik jk
  have hh : orient (moment i) (moment j) (moment k) =
      ((j.val:ℝ)-i.val)*(k.val-i.val)*(k.val-j.val) := by
    simp [orient,moment]; ring
  rw [hh]
  exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (coord_ne ij).symm)
    (sub_ne_zero.mpr (coord_ne ik).symm)) (sub_ne_zero.mpr (coord_ne jk).symm)

theorem shifted_regular {m} (p : Fin m → Plane) :
    ∀ᶠ n in atTop, Regular (shifted p n) := by
  apply Filter.Eventually.and
  · apply eventually_all.mpr; intro i
    apply eventually_all.mpr; intro j
    by_cases ne : i≠j
    · have h := avoid_linear (p i 0-p j 0) ((i.val:ℝ)-j.val) (sub_ne_zero.mpr (coord_ne ne))
      filter_upwards [h] with n hn
      intro _ eq
      apply hn
      change p i 0 + stepSize n * (i.val:ℝ) = p j 0 + stepSize n * (j.val:ℝ) at eq
      linear_combination eq
    · exact Eventually.of_forall fun _ h => (ne h).elim
  · apply eventually_all.mpr; intro i
    apply eventually_all.mpr; intro j
    apply eventually_all.mpr; intro k
    by_cases ne : i≠j ∧ i≠k ∧ j≠k
    · unfold shifted
      simp only [orient_shift]
      exact (avoid_quadratic _ _ _ (moments_regular.2 i j k ne.1 ne.2.1 ne.2.2)).mono
        fun _ h _ _ _ => h
    · exact Eventually.of_forall fun _ a b c => (ne ⟨a,b,c⟩).elim

theorem regular_dense {m} {p : Fin m → Plane} {S : Set (Fin m → Plane)} (hS : S ∈ 𝓝 p) :
    ∃ q ∈ S, Regular q := by
  have h : Tendsto (shifted p) atTop (𝓝 p) := by
    apply tendsto_pi_nhds.mpr; intro i
    have hc : Tendsto stepSize atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [shifted] using (tendsto_const_nhds (x:=p i)).add (hc.smul (tendsto_const_nhds (x:=moment i)))
  obtain ⟨n,hs,hr⟩ := ((h.eventually hS).and (shifted_regular p)).exists
  exact ⟨shifted p n,hs,hr⟩
end OnePlane
open OMA.S_mo_314983 Filter Set
open scoped Topology
namespace OnePlane
theorem rational_dense {m} : DenseRange (fun A : Fin m → QPoint => fun i => embed (A i)) := by
  have hr : DenseRange (fun A : QPoint => fun j => (A j:ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have he : DenseRange embed := (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ)).symm.surjective.denseRange.comp
    hr (PiLp.continuous_toLp ..)
  exact DenseRange.piMap (fun _ => he)

theorem rational_regular {m} (p : Fin m → Plane) :
    ∃ Q : Fin m → QPoint, Regular (fun i => embed (Q i)) ∧ ∀ i j k l,
      Disjoint (segment ℝ (p i) (p j)) (segment ℝ (p k) (p l)) →
      Disjoint (segment ℝ (embed (Q i)) (embed (Q j))) (segment ℝ (embed (Q k)) (embed (Q l))) := by
  obtain ⟨O,hO,ho,hp⟩ := mem_nhds_iff.mp (stable p)
  obtain ⟨q,hq,hr⟩ := regular_dense (ho.mem_nhds hp)
  obtain ⟨D,hD,hd,hqD⟩ := mem_nhds_iff.mp (regular_open hr)
  obtain ⟨A,hA⟩ := (rational_dense (m:=m)).exists_mem_open (hd.inter ho) ⟨q,hqD,hq⟩
  exact ⟨A,hD hA.1,hO hA.2⟩
end OnePlane
open OMA.S_mo_314983 Filter Set
open scoped Topology
namespace OnePlane

def Preserves {ι} (p q : ι → Plane) : Prop :=
  ∀ i j k l, Disjoint (segment ℝ (p i) (p j)) (segment ℝ (p k) (p l)) →
    Disjoint (segment ℝ (q i) (q j)) (segment ℝ (q k) (q l))

private theorem contact {n : ℕ} {G : SimpleGraph (Fin n)} {p q : Fin n → Plane}
    (hp : IsOnePlaneDrawing G p) (hq : Regular q) (safe : Preserves p q)
    {i j k l : Fin n} (e : G.Adj i j) (f : G.Adj k l)
    (diff : s(k,l) ≠ s(i,j))
    (cross : (openSegment ℝ (q i) (q j) ∩ openSegment ℝ (q k) (q l)).Nonempty) :
    (openSegment ℝ (p i) (p j) ∩ openSegment ℝ (p k) (p l)).Nonempty := by
  obtain ⟨x,xe,xf⟩ := cross
  have avoid1 := (hp.2 s(i,j) e).1
  have avoid2 := (hp.2 s(k,l) f).1
  change Disjoint (openSegment ℝ (p i) (p j)) _ at avoid1
  change Disjoint (openSegment ℝ (p k) (p l)) _ at avoid2
  obtain ⟨ik,il,jk,jl⟩ := hq.apart e.ne f.ne diff xe xf
  have hit : ¬ Disjoint (segment ℝ (p i) (p j)) (segment ℝ (p k) (p l)) :=
    fun h => Set.disjoint_left.mp (safe _ _ _ _ h) (openSegment_subset_segment _ _ _ xe)
      (openSegment_subset_segment _ _ _ xf)
  rw [Set.not_disjoint_iff] at hit
  obtain ⟨y,ye,yf⟩ := hit
  rw [←insert_endpoints_openSegment, Set.mem_insert_iff, Set.mem_insert_iff] at ye yf
  rcases ye with a|b|c
  · subst y
    rcases yf with u|v|w
    · exact (ik (hp.1 u)).elim
    · exact (il (hp.1 v)).elim
    · exact (Set.disjoint_left.mp avoid2 w ⟨i,rfl⟩).elim
  · subst y
    rcases yf with u|v|w
    · exact (jk (hp.1 u)).elim
    · exact (jl (hp.1 v)).elim
    · exact (Set.disjoint_left.mp avoid2 w ⟨j,rfl⟩).elim
  · rcases yf with u|v|w
    · subst y; exact (Set.disjoint_left.mp avoid1 c ⟨k,rfl⟩).elim
    · subst y; exact (Set.disjoint_left.mp avoid1 c ⟨l,rfl⟩).elim
    · exact ⟨y,c,w⟩

theorem transfer {n : ℕ} {G : SimpleGraph (Fin n)} {p q : Fin n → Plane}
    (hp : IsOnePlaneDrawing G p) (hq : Regular q) (safe : Preserves p q) :
    IsOnePlaneDrawing G q := by
  refine ⟨hq.injective,?_⟩
  intro e
  induction e using Sym2.ind with
  | _ i j =>
    intro he
    have adj : G.Adj i j := he
    constructor
    · rw [Set.disjoint_left]
      rintro _ hx ⟨v,rfl⟩
      exact hq.off adj.ne v hx
    · apply le_trans (Set.ncard_le_ncard (t:={f ∈ G.edgeSet | f ≠ s(i,j) ∧
          (edgeInterior p s(i,j) ∩ edgeInterior p f).Nonempty}) ?_) (hp.2 _ he).2
      intro f
      induction f using Sym2.ind with
      | _ k l =>
        rintro ⟨hf,ne,cross⟩
        exact ⟨hf,ne,contact hp hq safe adj (show G.Adj k l from hf) ne cross⟩
end OnePlane
open OMA.S_mo_314983
namespace OnePlane
theorem scale_safe {m} (p : Fin m → Plane) (t : ℝ) (nz : t ≠ 0) :
    Preserves p (fun i => t • p i) := by
  let L : Plane →ₗ[ℝ] Plane := t • LinearMap.id
  have Li : Function.Injective L := fun _ _ e => smul_right_injective Plane nz e
  intro i j k l dis
  change Disjoint (segment ℝ (L.toAffineMap (p i)) (L.toAffineMap (p j))) (segment ℝ (L.toAffineMap (p k)) (L.toAffineMap (p l)))
  rw [← image_segment ℝ L.toAffineMap, ← image_segment ℝ L.toAffineMap]
  exact Set.disjoint_image_of_injective Li dis

theorem scale_reg {m} {p : Fin m → Plane} (h : Regular p) (t : ℝ) (nz : t ≠ 0) :
    Regular (fun i => t • p i) := by
  constructor
  · intro i j ne e
    exact h.1 i j ne (mul_left_cancel₀ nz (show t*p i 0 = t*p j 0 from e))
  · intro i j k ij ik jk
    have e : orient (t • p i) (t • p j) (t • p k) = t^2 * orient (p i) (p j) (p k) := by
      unfold orient
      change (t*p j 0-t*p i 0)*(t*p k 1-t*p i 1)-(t*p j 1-t*p i 1)*(t*p k 0-t*p i 0)=_
      ring
    rw [e]; exact mul_ne_zero (pow_ne_zero _ nz) (h.2 i j k ij ik jk)
end OnePlane
open OMA.S_mo_314983 Filter Set
namespace OnePlane
def qo (a b c : QPoint) : ℚ := (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)
def regularQ {n} (p : Fin n → QPoint) : Prop :=
  (∀ i j, i ≠ j → p i 0 ≠ p j 0) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → qo (p i) (p j) (p k) ≠ 0

theorem lift_orient (a b c : QPoint) : orient (embed a) (embed b) (embed c) = (qo a b c : ℝ) := by
  unfold orient embed qo; push_cast; rfl

theorem lift_regular {n} (p : Fin n → QPoint) : Regular (embed ∘ p) ↔ regularQ p := by
  unfold Regular regularQ; simp only [Function.comp_apply,lift_orient]
  constructor <;> rintro ⟨x,y⟩ <;> constructor
  · intro i j h e; apply x i j h; change (p i 0 : ℝ)=p j 0; exact_mod_cast e
  · intro i j k ij ik jk e; apply y i j k ij ik jk; exact_mod_cast e
  · intro i j h e; apply x i j h; change (p i 0 : ℝ)=p j 0 at e; exact_mod_cast e
  · intro i j k ij ik jk e; apply y i j k ij ik jk; exact_mod_cast e

abbrev ZPoint := Fin 2 → ℤ
def castZ (p : ZPoint) : QPoint := fun c => p c
theorem clear_denoms {m} (A : Fin m → QPoint) :
    ∃ (t : ℚ) (P : Fin m → ZPoint), 0<t ∧ ∀ i c, ((P i c : ℤ):ℚ)=t*A i c := by
  let den (u : Fin m × Fin 2) := (A u.1 u.2).den
  let D := ∏ u, den u
  have pos : 0<D := Finset.prod_pos (fun u _ => (A u.1 u.2).den_pos)
  have dvd (i c) : (A i c).den ∣ D := Finset.dvd_prod_of_mem den (Finset.mem_univ (i,c))
  choose k hk using dvd
  refine ⟨D,fun i c => (k i c : ℤ)*(A i c).num,by exact_mod_cast pos,?_⟩
  intro i c
  have nz : ((A i c).den:ℚ) ≠ 0 := by exact_mod_cast (A i c).den_nz
  have frac := (div_eq_iff nz).mp (A i c).num_div_den
  rw [hk i c]
  push_cast
  linear_combination (k i c:ℚ)*frac

end OnePlane
open OMA.S_mo_314983
namespace OnePlane
theorem normalize_single {n} (G : SimpleGraph (Fin n)) (p : Fin n → Plane) (hp : IsOnePlaneDrawing G p) :
    ∃ B : Fin n → ZPoint, Regular (embed ∘ castZ ∘ B) ∧ IsOnePlaneDrawing G (embed ∘ castZ ∘ B) := by
  obtain ⟨A,reg,safe⟩ := rational_regular p
  have actual : IsOnePlaneDrawing G (embed ∘ A) := transfer hp reg safe
  obtain ⟨t,B,ht,eq⟩ := clear_denoms A
  have nz : (t:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have scaled : embed ∘ castZ ∘ B = (fun i => (t:ℝ) • embed (A i)) := by
    funext i; ext c
    change ((((B i c : ℤ):ℚ):ℝ))=(t:ℝ)*((A i c : ℚ):ℝ)
    exact_mod_cast eq i c
  have rg := scale_reg reg (t:ℝ) nz
  refine ⟨B,?_⟩
  rw [scaled]
  exact ⟨rg,transfer actual rg (scale_safe (embed ∘ A) _ nz)⟩
end OnePlane

theorem OMA.solution : OMA.R_mo_314983_R2.H1 := by
  intro n G p hp
  obtain ⟨B,hB,hd⟩ := OnePlane.normalize_single G p hp
  exact ⟨B,(OnePlane.lift_regular _).mp hB,hd⟩
