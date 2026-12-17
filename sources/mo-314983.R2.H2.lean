import OMAReductions.R_mo_314983_R2
open OMA.S_mo_314983 Filter
open scoped Topology
/-! Exact segment parameters for the straight-line drawing convention in MathOverflow 314983. -/
open OMA.S_mo_314983
namespace OnePlane
abbrev QPoint := Fin 2 → ℚ
def embed (a : QPoint) : Plane := WithLp.toLp 2 fun j => (a j : ℝ)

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

open OMA.S_mo_314983 Set
namespace OnePlane
def denom (a b c d : Plane) := (b 0-a 0)*(d 1-c 1)-(b 1-a 1)*(d 0-c 0)
def innerParam (x z : ℝ) : Prop := (0<x ∧ x<z) ∨ (z<x ∧ x<0)
def proper (a b c d : Plane) : Prop :=
  innerParam (orient a c d) (denom a b c d) ∧ innerParam (orient a c b) (denom a b c d)

private theorem param_iff {x z : ℝ} (hz : z ≠ 0) :
    innerParam x z ↔ 0 < x/z ∧ x/z < 1 := by
  rcases lt_or_gt_of_ne hz with h|h
  · rw [div_lt_iff_of_neg h,lt_div_iff_of_neg h]
    simp only [zero_mul,one_mul,innerParam]; grind
  · rw [div_lt_iff₀ h,lt_div_iff₀ h]
    simp only [zero_mul,one_mul,innerParam]; grind

private theorem cramer {a b c d : Plane} {t u : ℝ}
    (eq : (1-t) • a + t • b = (1-u) • c + u • d) :
    orient a c d = t*denom a b c d ∧ orient a c b = u*denom a b c d := by
  have x := congrArg (fun p : Plane => p 0) eq
  have y := congrArg (fun p : Plane => p 1) eq
  change (1-t)*a 0+t*b 0 = (1-u)*c 0+u*d 0 at x
  change (1-t)*a 1+t*b 1 = (1-u)*c 1+u*d 1 at y
  unfold orient denom
  constructor
  · linear_combination (c 1-d 1)*x + (d 0-c 0)*y
  · linear_combination (a 1-b 1)*x + (b 0-a 0)*y

theorem proper_iff {a b c d : Plane} (ncol : orient a c d ≠ 0 ∨ orient a c b ≠ 0) :
    proper a b c d ↔ (openSegment ℝ a b ∩ openSegment ℝ c d).Nonempty := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have hz : denom a b c d ≠ 0 := by
      intro z; rcases h₁ with ⟨h,h'⟩|⟨h,h'⟩ <;> linarith
    let t := orient a c d / denom a b c d
    let u := orient a c b / denom a b c d
    have ht : 0<t ∧ t<1 := (param_iff hz).mp h₁
    have hu : 0<u ∧ u<1 := (param_iff hz).mp h₂
    have eq : (1-t) • a + t • b = (1-u) • c + u • d := by
      ext k
      change (1-t)*a k+t*b k = (1-u)*c k+u*d k
      have hk : k=0 ∨ k=1 := by fin_cases k <;> decide
      rcases hk with rfl|rfl <;>
        dsimp only [t,u] <;> field_simp [hz] <;> unfold denom orient <;> ring
    exact ⟨_,⟨1-t,t,sub_pos.mpr ht.2,ht.1,sub_add_cancel _ _,rfl⟩,
      ⟨1-u,u,sub_pos.mpr hu.2,hu.1,sub_add_cancel _ _,eq.symm⟩⟩
  · rintro ⟨x,xe,xf⟩
    rw [openSegment_eq_image] at xe xf
    obtain ⟨t,ht,et⟩ := xe
    obtain ⟨u,hu,eu⟩ := xf
    obtain ⟨h₁,h₂⟩ := cramer (et.trans eu.symm)
    have hz : denom a b c d ≠ 0 := by
      rintro h
      rw [h,mul_zero] at h₁ h₂
      exact ncol.elim (· h₁) (· h₂)
    constructor
    · rw [param_iff hz,h₁,mul_div_cancel_right₀ _ hz]; exact ht
    · rw [param_iff hz,h₂,mul_div_cancel_right₀ _ hz]; exact hu
end OnePlane

open OMA.S_mo_314983 Set
namespace OnePlane

def qo (a b c : QPoint) : ℚ := (b 0-a 0)*(c 1-a 1)-(b 1-a 1)*(c 0-a 0)
def qd (a b c d : QPoint) : ℚ := (b 0-a 0)*(d 1-c 1)-(b 1-a 1)*(d 0-c 0)
def insideQ (x z : ℚ) : Prop := (0<x ∧ x<z) ∨ (z<x ∧ x<0)
def regularQ {n} (p : Fin n → QPoint) : Prop :=
  (∀ i j, i ≠ j → p i 0 ≠ p j 0) ∧
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → qo (p i) (p j) (p k) ≠ 0

def crossesQ {n} (p : Fin n → QPoint) (i j k l : Fin n) : Prop :=
  i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧
    insideQ (qo (p i) (p k) (p l)) (qd (p i) (p j) (p k) (p l)) ∧
    insideQ (qo (p i) (p k) (p j)) (qd (p i) (p j) (p k) (p l))

def certificate {n} (G : SimpleGraph (Fin n)) (p : Fin n → QPoint) : Prop :=
  regularQ p ∧ ∀ i j k l u v, G.Adj i j → G.Adj k l → G.Adj u v →
    crossesQ p i j k l → crossesQ p i j u v → s(k,l)=s(u,v)

theorem lift_orient (a b c : QPoint) : orient (embed a) (embed b) (embed c) = (qo a b c : ℝ) := by
  unfold orient embed qo; push_cast; rfl

theorem lift_denom (a b c d : QPoint) : denom (embed a) (embed b) (embed c) (embed d) = (qd a b c d : ℝ) := by
  unfold denom embed qd; push_cast; rfl

theorem lift_regular {n} (p : Fin n → QPoint) : Regular (embed ∘ p) ↔ regularQ p := by
  unfold Regular regularQ; simp only [Function.comp_apply,lift_orient]
  constructor <;> rintro ⟨x,y⟩ <;> constructor
  · intro i j h e; apply x i j h; change (p i 0 : ℝ)=p j 0; exact_mod_cast e
  · intro i j k ij ik jk e; apply y i j k ij ik jk; exact_mod_cast e
  · intro i j h e; apply x i j h; change (p i 0 : ℝ)=p j 0 at e; exact_mod_cast e
  · intro i j k ij ik jk e; apply y i j k ij ik jk; exact_mod_cast e

private theorem lift_proper (a b c d : QPoint) : proper (embed a) (embed b) (embed c) (embed d) ↔
    insideQ (qo a c d) (qd a b c d) ∧ insideQ (qo a c b) (qd a b c d) := by
  simp only [proper,innerParam,insideQ,lift_orient,lift_denom]; norm_cast

theorem crossing_test {n} {p : Fin n → QPoint} (hr : Regular (embed ∘ p)) {i j k l : Fin n}
    (ij : i≠j) (kl : k≠l) (ne : s(k,l) ≠ s(i,j)) :
    crossesQ p i j k l ↔ (edgeInterior (embed ∘ p) s(i,j) ∩ edgeInterior (embed ∘ p) s(k,l)).Nonempty := by
  change _ ↔ (openSegment ℝ (embed (p i)) (embed (p j)) ∩ openSegment ℝ (embed (p k)) (embed (p l))).Nonempty
  constructor
  · rintro ⟨ik,_,jk,_,x,y⟩
    exact (proper_iff (Or.inr (hr.2 i k j ik ij jk.symm))).mp ((lift_proper ..).mpr ⟨x,y⟩)
  · intro meet
    obtain ⟨z,ze,zf⟩ := meet
    obtain ⟨ik,il,jk,jl⟩ := hr.apart ij kl ne ze zf
    exact ⟨ik,il,jk,jl,(lift_proper ..).mp ((proper_iff (Or.inr (hr.2 i k j ik ij jk.symm))).mpr ⟨z,ze,zf⟩)⟩

private theorem separate {n} {p : Fin n → QPoint} {i j k l : Fin n}
    (h : crossesQ p i j k l) : s(k,l) ≠ s(i,j) := by
  intro eq
  have hh : k=i ∨ k=j := Sym2.mem_iff.mp (eq ▸ (Sym2.mem_mk_left k l))
  exact hh.elim (fun f => h.1 f.symm) (fun f => h.2.2.1 f.symm)

theorem certify_iff {n} {G : SimpleGraph (Fin n)} {p : Fin n → QPoint} :
    certificate G p ↔ regularQ p ∧ IsOnePlaneDrawing G (embed ∘ p) := by
  constructor
  · rintro ⟨hr,cert⟩
    have reg := (lift_regular p).mpr hr
    refine ⟨hr,reg.injective,?_⟩
    intro e
    induction e using Sym2.ind with | _ i j =>
      intro e
      have ij : G.Adj i j := e
      constructor
      · rw [Set.disjoint_left]; rintro _ x ⟨k,rfl⟩; exact reg.off ij.ne k x
      · apply (Set.ncard_le_one).mpr
        intro f
        induction f using Sym2.ind with | _ k l =>
          rintro ⟨f,ne,m⟩ g
          induction g using Sym2.ind with | _ u v =>
            rintro ⟨g,ne',m'⟩
            have kl : G.Adj k l := f
            have uv : G.Adj u v := g
            exact cert _ _ _ _ _ _ ij kl uv ((crossing_test reg ij.ne kl.ne ne).mpr m)
              ((crossing_test reg ij.ne uv.ne ne').mpr m')
  · rintro ⟨hr,hd⟩
    have reg := (lift_regular p).mpr hr
    refine ⟨hr,?_⟩
    intro i j k l u v ij kl uv m m'
    apply (Set.ncard_le_one).mp (hd.2 s(i,j) ij).2 s(k,l) ?_ s(u,v) ?_
    · exact ⟨kl,separate m,(crossing_test reg ij.ne kl.ne (separate m)).mp m⟩
    · exact ⟨uv,separate m',(crossing_test reg ij.ne uv.ne (separate m')).mp m'⟩
end OnePlane

open OMA.S_mo_314983
namespace OnePlane
abbrev ZPoint := Fin 2 → ℤ
def castZ (p : ZPoint) : QPoint := fun c => p c
/-- The arithmetic test only uses rational operations on embedded integral inputs.
There is no bound on the magnitude of the integral coordinates. -/
def CoversZ (n m : ℕ) (A : Fin m → ZPoint) : Prop :=
  regularQ (castZ ∘ A) ∧ ∀ G : SimpleGraph (Fin n),
    (∃ B : Fin n → ZPoint, certificate G (castZ ∘ B)) →
    ∃ e : Fin n ↪ Fin m, certificate G (castZ ∘ A ∘ e)

end OnePlane

theorem OMA.solution : OMA.R_mo_314983_R2.H2 := by
  intro n G B
  exact OnePlane.certify_iff (G:=G) (p:=OnePlane.castZ ∘ B)
