import OMAStatements.S_oeis_a110312

/-
Related work. Kish (2026) reports the impossibility of a two-piece
polygonal dissection into an arbitrary rectangle for n ≥ 5
(https://hexagonmath.org/2611.01467v1), and a restricted three-piece
hexagon-to-square result for at most eight reflex corners
(https://hexagonmath.org/2612.00207v1). The argument below was developed
separately. It treats the square, using disk covers, area and vertex
counts. For two subsets and equal area, it needs no polygonal boundary.
Neither reference is used as a hypothesis.
-/

namespace OMA.TwoWitness
open OMA.S_oeis_a110312 Set Filter Topology
open scoped Classical

theorem target_closed (s : ℝ) : IsClosed (square s) := by
  have h (i : Fin 2) : Continuous (fun p:P => p i) := by fun_prop
  exact (isClosed_le continuous_const (h 0)).inter ((isClosed_le (h 0) continuous_const).inter
    ((isClosed_le continuous_const (h 1)).inter (isClosed_le (h 1) continuous_const)))

theorem poly_closed (n : ℕ) : IsClosed (regularPolygon n) :=
  ((Set.finite_range _).isCompact_convexHull ℝ).isClosed

theorem dist_sq (p q : P) : dist p q ^ 2=(p 0-q 0)^2+(p 1-q 1)^2 := by
  rw [EuclideanSpace.dist_sq_eq,Fin.sum_univ_two]; simp [Real.dist_eq,sq_abs]

theorem vertex_dist (n j : ℕ) : dist (vertex n j) 0=1 := by
  have hh := dist_sq (vertex n j) 0
  change dist (vertex n j) 0 ^ 2=(Real.cos _-0)^2+(Real.sin _-0)^2 at hh
  rw [sub_zero,sub_zero,Real.cos_sq_add_sin_sq] at hh
  nlinarith [dist_nonneg (x:=vertex n j) (y:=0)]

theorem endpoint_contact {x s a b R : ℝ} (hx : 0≤x) (hs : x ≤ s)
    (low : (0-a)^2+b≤R) (high : (s-a)^2+b≤R) (hit : (x-a)^2+b=R) : x=0 ∨ x=s := by
  by_contra! h
  have h1 : 0<x := lt_of_le_of_ne hx (Ne.symm h.1)
  have h2 : x<s := lt_of_le_of_ne hs h.2
  have same : (s-x)*(R-((0-a)^2+b))+x*(R-((s-a)^2+b)) = -s*x*(s-x) := by rw [← hit]; ring
  have pos := mul_pos (mul_pos (h1.trans h2) h1) (sub_pos.mpr h2)
  nlinarith only [same,pos,mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr low),mul_nonneg hx (sub_nonneg.mpr high)]

open Real

/-- Covering the square by two images of subsets of the unit disk forces
5 s² ≤ 16. Five square points otherwise form an odd cycle of distances > 2. -/
theorem two_cover_side {n : ℕ} {s : ℝ} (hs : 0 < s)
    (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon n) (hB : (⋃ i,g i '' C i) = square s) :
    5*s^2 ≤ 16 := by
  have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩; exact (vertex_dist n j).le
  have cov (p : P) (hp : p ∈ square s) : ∃ i : Fin 2, dist p (g i 0) ≤ 1 := by
    rw [← hB] at hp
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hp
    refine ⟨i, ?_⟩
    rw [(g i).dist_eq]
    exact disk (by rw [← hA]; exact mem_iUnion.mpr ⟨i,hz⟩)
  have diff {p q : P} {i j : Fin 2} (hp : dist p (g i 0) ≤ 1)
      (hq : dist q (g j 0) ≤ 1) (far : dist p q ^ 2 > 4) : i ≠ j := by
    rintro rfl
    have hu := dist_triangle_right p q (g i 0)
    have h' : dist p q ≤ 2 := by linarith
    nlinarith [dist_nonneg (x := p) (y := q)]
  by_contra! big
  obtain ⟨a,ha⟩ := cov !₂[0,0] ⟨le_rfl,hs.le,le_rfl,hs.le⟩
  obtain ⟨b,hb⟩ := cov !₂[s,s] ⟨hs.le,le_rfl,hs.le,le_rfl⟩
  obtain ⟨c,hc⟩ := cov !₂[0,s/2] ⟨le_rfl,hs.le,show 0 ≤ s/2 by linarith,show s/2 ≤ s by linarith⟩
  obtain ⟨d,hd⟩ := cov !₂[s,0] ⟨hs.le,le_rfl,le_rfl,hs.le⟩
  obtain ⟨e,he⟩ := cov !₂[s/2,s] ⟨show 0 ≤ s/2 by linarith,show s/2 ≤ s by linarith,hs.le,le_rfl⟩
  have ab := diff ha hb (by rw [dist_sq]; change (0-s)^2+(0-s)^2>4; nlinarith)
  have bc := diff hb hc (by rw [dist_sq]; change (s-0)^2+(s-s/2)^2>4; nlinarith)
  have cd := diff hc hd (by rw [dist_sq]; change (0-s)^2+(s/2-0)^2>4; nlinarith)
  have de := diff hd he (by rw [dist_sq]; change (s-s/2)^2+(0-s)^2>4; nlinarith)
  have ea := diff he ha (by rw [dist_sq]; change (s/2-0)^2+(s-0)^2>4; nlinarith)
  omega

/-- Two points in the upper semicircle with x coordinates in a strip of
width s, and symmetric coordinate bounds [-r/2,r/2]. -/
theorem arcWidth {x y z t r s : ℝ} (h : x^2+y^2=1) (k : z^2+t^2=1)
    (hy : 0 ≤ y) (ht : 0 ≤ t) (ord : z ≤ x)
    (left : -r ≤ 2*z) (right : 2*x ≤ r) (width : x-z ≤ s) (hr : 0 ≤ r) :
    (x-z)^2+(y-t)^2 ≤ r*s := by
  apply le_trans _ (mul_le_mul_of_nonneg_left width hr)
  rcases le_total y t with le|le
  · nlinarith only [h,k,mul_nonneg hy (sub_nonneg.mpr le),
      mul_nonneg (sub_nonneg.mpr ord) (sub_nonneg.mpr right)]
  · nlinarith only [h,k,mul_nonneg ht (sub_nonneg.mpr le),
      mul_nonneg (sub_nonneg.mpr ord) (sub_nonneg.mpr left)]

/-- If the disk covers both ends of a horizontal side, its circle below
the centre can meet the square only at those ends. -/
theorem lowerContact {s a b x y : ℝ} (x0 : 0 ≤ x) (xs : x ≤ s) (y0 : 0 ≤ y)
    (left : (0-a)^2+b^2 ≤ 1) (right : (s-a)^2+b^2 ≤ 1)
    (hit : (x-a)^2+(y-b)^2=1) (lower : y < b) : (x=0 ∨ x=s) ∧ y=0 := by
  have bound : (x-a)^2+b^2 ≤ 1 := by
    rcases le_total x (2*a) with le|le
    · nlinarith only [left,mul_nonneg x0 (sub_nonneg.mpr le)]
    · nlinarith only [right,mul_nonneg (sub_nonneg.mpr xs)
        (show 0 ≤ s+x-2*a by linarith)]
  have yz : y=0 := by
    by_contra h
    have pos := mul_pos (lt_of_le_of_ne y0 (Ne.symm h)) (show 0 < 2*b-y by linarith)
    nlinarith only [bound,hit,pos]
  refine ⟨endpoint_contact x0 xs left right ?_,yz⟩
  rw [yz] at hit
  linarith

noncomputable section
variable {n : ℕ} [NeZero n]

/-- Every m+1 marked vertices on a cyclic n-set contain a pair with both
circular spacings at least m, provided 2m ≤ n. -/
theorem cyclicGap (A : Finset (ZMod n)) (k : ℕ) (hk : 2*k ≤ n)
    (many : k < A.card) :
    ∃ i ∈ A, ∃ d : ℕ, k ≤ d ∧ d+k ≤ n ∧ i+(d:ZMod n) ∈ A := by
  by_contra! h
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
  let T (b : ℕ) := Finset.univ.filter (fun y : ZMod n =>
    ∃ i ∈ A, ∃ d : ℕ, k ≤ d ∧ d ≤ k+b ∧ i+(d:ZMod n)=y)
  have miss (b : ℕ) (hb : b+2*k ≤ n) : Disjoint A (T b) := by
    apply Finset.disjoint_left.mpr
    intro x hx ht
    obtain ⟨i,hi,d,lo,up,rfl⟩ := (Finset.mem_filter.mp ht).2
    exact h i hi d lo (by omega) hx
  have grow (b : ℕ) (hb : b+2*k ≤ n) : A.card+b ≤ (T b).card := by
    induction b with
    | zero =>
      have sub : A.image (fun i => i+(k:ZMod n)) ⊆ T 0 := by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,k,le_rfl,le_rfl,rfl⟩
      have count := Finset.card_le_card sub
      rw [Finset.card_image_of_injective _ (fun x y e => add_right_cancel e)] at count
      exact count
    | succ b ih =>
      have old := ih (by omega)
      have sub : T b ⊆ T (b+1) := by
        intro x hx
        obtain ⟨i,hi,d,lo,up,rfl⟩ := (Finset.mem_filter.mp hx).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,d,lo,by omega,rfl⟩
      have strict : T b ⊂ T (b+1) := by
        refine ⟨sub,?_⟩
        intro rev
        have shift (x : ZMod n) (hx : x ∈ T b) : x+1 ∈ T b := by
          apply rev
          obtain ⟨i,hi,d,lo,up,rfl⟩ := (Finset.mem_filter.mp hx).2
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,i,hi,d+1,by omega,by omega,by simp [add_assoc]⟩
        have start : a+(k:ZMod n) ∈ T b :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,a,ha,k,le_rfl,by omega,rfl⟩
        have full (m : ℕ) : a+(k:ZMod n)+m ∈ T b := by
          induction m with
          | zero => simpa
          | succ m ih => simpa [add_assoc] using shift _ ih
        have bad := full (-(k:ZMod n)).val
        simp at bad
        exact Finset.disjoint_left.mp (miss b (by omega)) ha bad
      have step := Finset.card_lt_card strict
      omega
  have upper := Finset.card_le_univ (A ∪ T (n-2*k))
  rw [Finset.card_union_of_disjoint (miss _ (by omega)),ZMod.card] at upper
  have lower := grow (n-2*k) (by omega)
  omega

theorem cyclicChord (i : ZMod n) (d : ℕ) (hd : d ≤ n) :
    dist (vertex n (i+(d:ZMod n)).val) (vertex n i.val)^2 = 2-2*Real.cos (2*π*d/n) := by
  have pn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have eq : ((i+d:ZMod n).val : ℝ) = (i.val:ℝ)+d ∨
      ((i+d:ZMod n).val : ℝ) = (i.val:ℝ)+d-n := by
    have hh : (i+d:ZMod n).val = (i.val+d)%n := by
      rw [ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]
    rcases lt_or_ge (i.val+d) n with lt|le
    · left; rw [hh,Nat.mod_eq_of_lt lt]; push_cast; rfl
    · right
      rw [hh,Nat.mod_eq_sub_mod le,Nat.mod_eq_of_lt (by have := ZMod.val_lt i; omega)]
      rw [Nat.cast_sub le,Nat.cast_add]
  have cosEq : Real.cos (2*π*(i+d:ZMod n).val/n - 2*π*i.val/n)=Real.cos (2*π*d/n) := by
    rcases eq with e|e
    · rw [e]; congr 1; ring
    · rw [e,show 2*π*((i.val:ℝ)+d-n)/n-2*π*i.val/n=2*π*d/n-2*π by field_simp; ring,
        Real.cos_sub_two_pi]
  rw [dist_sq,←cosEq,Real.cos_sub]
  dsimp [vertex]
  linarith only [Real.cos_sq_add_sin_sq (2*π*(i+d:ZMod n).val/n),Real.cos_sq_add_sin_sq (2*π*i.val/n)]

omit [NeZero n] in
theorem regRadius (g : P ≃ᵢ P) (i : ZMod n) :
    (g (vertex n i.val) 0-g 0 0)^2+(g (vertex n i.val) 1-g 0 1)^2=1 := by
  rw [←dist_sq,g.dist_eq]; rw [vertex_dist]; norm_num

omit [NeZero n] in
/-- At a vertex not reached by the second motion, every direction into
the polygon must initially enter the square under the first motion. -/
theorem cornerDirection {s : ℝ} (g h : P ≃ᵢ P)
    (cover : ∀ z ∈ regularPolygon n, g z ∈ square s ∨ h z ∈ square s)
    (v : P) (hv : v ∈ regularPolygon n) (miss : h v ∉ square s)
    (z : P) (hz : z ∈ regularPolygon n) (a : Fin 2) :
    (g v a = 0 → 0 ≤ g z a) ∧ (g v a = s → g z a ≤ s) := by
  let p (t : ℝ) := (1-t) • v + t • z
  have cont : Continuous (fun t => h (p t)) := h.continuous.comp (by unfold p; fun_prop)
  have m : h (p 0) ∈ (square s)ᶜ := by simpa [p] using miss
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), h (p t) ∈ (square s)ᶜ :=
    (cont.continuousWithinAt).eventually ((target_closed s).isOpen_compl.mem_nhds m)
  have lo : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have up : ∀ᶠ t in 𝓝[>] (0:ℝ), t<1 := (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,mt,lt,ut⟩ := (ev.and (lo.and up)).exists
  have mem : p t ∈ regularPolygon n :=
    convex_convexHull ℝ _ hv hz (sub_nonneg.mpr ut.le) lt.le (by ring)
  have sq := (cover _ mem).resolve_right mt
  have coord : 0 ≤ g (p t) a ∧ g (p t) a ≤ s := by
    obtain ⟨l,r,u,w⟩ := sq
    fin_cases a
    · exact ⟨l,r⟩
    · exact ⟨u,w⟩
  have eq : g (p t) = (1-t) • g v + t • g z := by
    let f := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    have ee := f.apply_lineMap v z t
    rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module] at ee
    exact ee
  rw [eq] at coord
  change 0 ≤ (1-t) * g v a + t * g z a ∧ (1-t) * g v a + t * g z a ≤ s at coord
  constructor
  · intro e; rw [e] at coord; by_contra! bad
    nlinarith only [coord.1,mul_neg_of_pos_of_neg lt bad]
  · intro e; rw [e] at coord; by_contra! bad
    nlinarith only [coord.2,mul_pos lt (sub_pos.mpr bad)]

theorem regMem (i : ZMod n) : vertex n i.val ∈ regularPolygon n :=
  subset_convexHull ℝ _ ⟨⟨i.val,ZMod.val_lt i⟩,rfl⟩
end

noncomputable section
variable {n : ℕ} [NeZero n]

open MeasureTheory
open scoped ENNReal
theorem vertexRotation (i : ZMod n) :
    let x := vertex n i.val
    let y := vertex n (i+1).val
    let t := 2*π/n
    y 0 = Real.cos t*x 0-Real.sin t*x 1 ∧ y 1 = Real.sin t*x 0+Real.cos t*x 1 := by
  let a := 2*π*i.val/n
  let b := 2*π*(i+1).val/n
  let t := 2*π/n
  have pn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have inc : b = a+t ∨ b=a+t-2*π := by
    have hh : (i+1).val = (i.val+1)%n := by
      simpa only [Nat.cast_one] using (show (i+(↑(1:ℕ):ZMod n)).val = (i.val+1)%n by
        rw [ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod])
    rcases lt_or_ge (i.val+1) n with lt|le
    · left; unfold b a t; rw [hh,Nat.mod_eq_of_lt lt,Nat.cast_add,Nat.cast_one]; ring
    · right; unfold b a t
      rw [hh,Nat.mod_eq_sub_mod le,Nat.mod_eq_of_lt (by have := ZMod.val_lt i; omega)]
      rw [Nat.cast_sub le,Nat.cast_add,Nat.cast_one]
      field_simp
  change Real.cos b = Real.cos t*Real.cos a-Real.sin t*Real.sin a ∧
    Real.sin b = Real.sin t*Real.cos a+Real.cos t*Real.sin a
  rcases inc with e|e
  · rw [e,Real.cos_add,Real.sin_add]; constructor <;> ring
  · rw [e,Real.cos_sub_two_pi,Real.sin_sub_two_pi,Real.cos_add,Real.sin_add]; constructor <;> ring

theorem dualLocal (c s A B : ℝ) (trig : c^2+s^2=1) (lo : 0.30 ≤ c) (hi : c<1)
    (l : c*A+s*B ≤ A) (r : c*A-s*B ≤ A) : 0 ≤ A ∧ 13*B^2 ≤ 7*A^2 := by
  constructor
  · by_contra! h
    nlinarith only [l,r,mul_neg_of_pos_of_neg (sub_pos.mpr hi) h]
  · have zz := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)
    have hsq : (1-c)*((1+c)*B^2-(1-c)*A^2) ≤ 0 := by
      linarith only [zz,congrArg (fun z : ℝ => z*B^2) trig]
    have w : (1+c)*B^2-(1-c)*A^2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hsq (sub_pos.mpr hi)
    linarith only [w,mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg A),
      mul_nonneg (sub_nonneg.mpr lo) (sq_nonneg B)]

theorem inDiskSupport (hn : 5 ≤ n) (f : StrongDual ℝ P) (x : P)
    (hx : dist x 0 ≤ 0.805) : ∃ i : ZMod n, f x ≤ f (vertex n i.val) := by
  let a := f !₂[1,0]
  let b := f !₂[0,1]
  have eval (p : P) : f p = a*p 0+b*p 1 := by
    have decomp : p = p 0 • (!₂[1,0]:P) + p 1 • (!₂[0,1]:P) := by
      ext k; fin_cases k <;> simp
    calc f p = f (p 0 • (!₂[1,0]:P) + p 1 • (!₂[0,1]:P)) := congrArg f decomp
         _ = _ := by rw [map_add,map_smul,map_smul]; change p 0*a+p 1*b=_; ring
  let t := 2*π/n
  let c := Real.cos t
  let s := Real.sin t
  have trig : c^2+s^2=1 := Real.cos_sq_add_sin_sq _
  have bound : t ≤ 2*π/5 := by
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hn)
  have lo : 0.30 ≤ c := by
    have bnd : 0.30 ≤ Real.cos (2*π/5) := by
      rw [show 2*π/5=2*(π/5) by ring,Real.cos_two_mul,Real.cos_pi_div_five]
      nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg (5:ℝ),
        show 2.23 ≤ Real.sqrt 5 by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg (5:ℝ)]]
    exact bnd.trans (Real.cos_le_cos_of_nonneg_of_le_pi (by unfold t; positivity)
      (by linarith [Real.pi_pos]) bound)
  have hi : c<1 := by
    have tp : 0 < t := by unfold t; positivity
    have hh := Real.cos_le_one_sub_mul_cos_sq (show |t| ≤ π by rw [abs_of_pos tp]; linarith [Real.pi_pos])
    have prod : 0 < 2/π^2*t^2 := by positivity
    unfold c; linarith
  obtain ⟨i,_,best⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod n)) (fun i => f (vertex n i.val))
    Finset.univ_nonempty
  refine ⟨i,?_⟩
  let v := vertex n i.val
  let A := a*v 0+b*v 1
  let B := b*v 0-a*v 1
  have l : c*A+s*B ≤ A := by
    have w := best (i+1) (Finset.mem_univ _)
    change f (vertex n (i+1).val) ≤ f (vertex n i.val) at w
    rw [eval,eval,(vertexRotation i).1,(vertexRotation i).2] at w
    dsimp [c,s,t,A,B,v]
    linarith only [w]
  have r : c*A-s*B ≤ A := by
    have w := best (i-1) (Finset.mem_univ _)
    change f (vertex n (i-1).val) ≤ f (vertex n i.val) at w
    rw [eval,eval] at w
    let u := vertex n (i-1).val
    have h := vertexRotation (i-1)
    rw [sub_add_cancel] at h
    change v 0=c*u 0-s*u 1 ∧ v 1=s*u 0+c*u 1 at h
    have x0 : u 0=c*v 0+s*v 1 := by
      rw [h.1,h.2]; linear_combination -(u 0)*trig
    have x1 : u 1=c*v 1-s*v 0 := by
      rw [h.1,h.2]; linear_combination -(u 1)*trig
    change a*u 0+b*u 1 ≤ A at w
    rw [x0,x1] at w
    dsimp [A,B] at w ⊢
    linarith only [w]
  obtain ⟨nonneg,co⟩ := dualLocal c s A B trig lo hi l r
  have unit : (v 0)^2+(v 1)^2=1 := by
    have u := dist_sq v 0
    have d : dist v 0=1 := vertex_dist _ _
    simp [d] at u; linarith
  have mag : a^2+b^2=A^2+B^2 := by
    dsimp [A,B]; linear_combination -(a^2+b^2)*unit
  have d2 : x 0 ^2 + x 1 ^2 ≤ 0.805^2 := by
    have u := pow_le_pow_left₀ dist_nonneg hx 2
    rw [dist_sq] at u; simpa using u
  have cross := mul_le_mul_of_nonneg_left d2 (add_nonneg (sq_nonneg a) (sq_nonneg b))
  have pos : (a*x 0+b*x 1)^2 ≤ A^2 := by
    nlinarith only [cross,mag,co,sq_nonneg (a*x 1-b*x 0),sq_nonneg A]
  rw [eval,eval]
  change a*x 0+b*x 1 ≤ A
  nlinarith only [pos,nonneg]

theorem innerDisk (hn : 5 ≤ n) :
    Metric.closedBall (0:P) 0.805 ⊆ regularPolygon n := by
  intro x hx
  by_contra h
  obtain ⟨f,t,below,above⟩ := geometric_hahn_banach_closed_point
    (show Convex ℝ (regularPolygon n) from convex_convexHull _ _) (poly_closed n) h
  obtain ⟨i,hi⟩ := inDiskSupport (n:=n) hn f x hx
  exact not_lt_of_ge hi ((below _ (regMem i)).trans above)

theorem volumeSquare (s : ℝ) : volume (square s) = (ENNReal.ofReal s)^2 := by
  let I := Icc (0 : Fin 2 → ℝ) (fun _ => s)
  have pre : square s = WithLp.ofLp ⁻¹' I := by
    ext x; change (_ ∧ _ ∧ _ ∧ _) ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ s)
    constructor
    · rintro ⟨l,r,u,v⟩; constructor <;> intro i <;> fin_cases i
      · exact l
      · exact u
      · exact r
      · exact v
    · rintro ⟨l,r⟩; exact ⟨l 0,r 0,l 1,r 1⟩
  rw [pre,(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet]
  simp [Real.volume_Icc_pi,sq]

theorem volumePiece (S : Set P) (poly : IsPolygonalPiece S) :
    volume S ≤ volume (interior S) := by
  obtain ⟨T,eq⟩ := poly.1
  let tri (u : Fin 3 → P) := convexHull ℝ (Set.range u)
  have ev : ∀ᵐ x ∂(volume : Measure P), ∀ u : T, x ∉ frontier (tri u.val) := by
    apply ae_all_iff.mpr
    intro u
    exact ae_iff.mpr (by simpa only [not_not,ofPred_mem_eq] using
      (convex_convexHull ℝ (Set.range u.val)).addHaar_frontier (volume : Measure P))
  apply measure_mono_ae
  filter_upwards [ev] with x hx h
  rw [eq] at h
  obtain ⟨u,hu,mem⟩ := mem_iUnion₂.mp h
  have hh : x ∈ interior (tri u) := by
    by_contra bad
    exact hx ⟨u,hu⟩ ⟨subset_closure mem,bad⟩
  apply interior_mono _ hh
  intro y hy; rw [eq]; exact mem_iUnion₂.mpr ⟨u,hu,hy⟩

theorem volumeRigid (g : P ≃ᵢ P) (S : Set P) : volume (g '' S) = volume S := by
  rw [←EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact g.isometry.euclideanHausdorffMeasure_image S

/-- Piece boundaries have area zero, so disjoint interiors suffice for
exact additivity with any finite number of polygonal pieces. -/
theorem sumPieces {k : ℕ} (C : Fin k → Set P)
    (thin : ∀ i, volume (C i) ≤ volume (interior (C i)))
    (separate : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j))) :
    volume (⋃ i,C i) = ∑ i, volume (C i) := by
  apply le_antisymm (measure_iUnion_fintype_le _ C)
  apply (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => thin i)).trans
  have eq := measure_iUnion (μ:=volume) (f:=fun i => interior (C i))
    separate (fun _ => isOpen_interior.measurableSet)
  rw [tsum_fintype] at eq
  rw [←eq]; exact measure_mono (iUnion_mono (fun _ => interior_subset))

theorem dissectionVolume {A B : Set P} {k : ℕ} (h : DissectsInto A B k) :
    volume A = volume B := by
  obtain ⟨C,g,poly,hA,pre,hB,post⟩ := h
  have moved (i : Fin k) : volume (g i '' C i) ≤ volume (interior (g i '' C i)) := by
    rw [volumeRigid]
    apply (volumePiece (C i) (poly i)).trans
    rw [←volumeRigid (g i) (interior (C i))]
    exact measure_mono ((g i).toHomeomorph.image_interior (C i)).le
  rw [←hA,←hB,sumPieces C (fun i => volumePiece _ (poly i)) pre,
    sumPieces (fun i => g i '' C i) moved post]
  exact Finset.sum_congr rfl fun i _ => (volumeRigid (g i) (C i)).symm

theorem determinedArea {A : Set P} {s : ℝ} {k : ℕ} (hs : 0 < s)
    (h : DissectsInto A (square s) k) : s^2 = (volume A).toReal := by
  rw [dissectionVolume h,volumeSquare,ENNReal.toReal_pow,ENNReal.toReal_ofReal hs.le]

theorem areaLower (hn : 5 ≤ n) {s : ℝ} (hs : 0 < s)
    (h : volume (regularPolygon n) = volume (square s)) : 2 < s^2 := by
  have bound : volume (Metric.closedBall (0:P) 0.805) ≤ volume (square s) := by
    rw [←h]
    exact measure_mono (innerDisk hn)
  rw [EuclideanSpace.volume_closedBall_fin_two,volumeSquare,←ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 0.805),
    ←ENNReal.ofReal_mul (by positivity),←ENNReal.ofReal_pow hs.le] at bound
  have real := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp bound
  linarith [Real.pi_gt_d2]
end

noncomputable section
variable {n : ℕ} [NeZero n]

open MeasureTheory
open scoped ENNReal
theorem volumeRect (a b c d : ℝ) :
    volume {p : P | a ≤ p 0 ∧ p 0 ≤ b ∧ c ≤ p 1 ∧ p 1 ≤ d} =
      ENNReal.ofReal (b-a)*ENNReal.ofReal (d-c) := by
  let I := Icc (![a,c] : Fin 2 → ℝ) ![b,d]
  have pre : {p : P | a ≤ p 0 ∧ p 0 ≤ b ∧ c ≤ p 1 ∧ p 1 ≤ d} = WithLp.ofLp ⁻¹' I := by
    ext x; change (_ ∧ _ ∧ _ ∧ _) ↔ (∀ i, ![a,c] i ≤ x i) ∧ (∀ i, x i ≤ ![b,d] i)
    constructor
    · rintro ⟨l,r,u,v⟩; constructor <;> intro i <;> fin_cases i
      · exact l
      · exact u
      · exact r
      · exact v
    · rintro ⟨l,r⟩; exact ⟨l 0,r 0,l 1,r 1⟩
  rw [pre,(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet]
  simp [Real.volume_Icc_pi]

theorem hexBoundary : regularPolygon 6 ⊆ {p : P | |p 1| ≤ 0.87 ∧ |p 0|+0.57*|p 1| ≤ 1} := by
  have shape : Convex ℝ {p : P | |p 1| ≤ 0.87 ∧ |p 0|+0.57*|p 1| ≤ 1} := by
    intro x hx y hy a b ha hb eq
    obtain ⟨x1,x2⟩ := hx
    obtain ⟨y1,y2⟩ := hy
    have le (i : Fin 2) : |(a • x + b • y) i| ≤ a*|x i|+b*|y i| := by
      change |a*x i+b*y i| ≤ _
      simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x i) (b*y i)
    constructor
    · linarith only [le 1,eq,mul_le_mul_of_nonneg_left x1 ha,mul_le_mul_of_nonneg_left y1 hb]
    · linarith only [le 0,le 1,eq,mul_le_mul_of_nonneg_left x2 ha,mul_le_mul_of_nonneg_left y2 hb]
  apply convexHull_min _ shape
  rintro _ ⟨i,rfl⟩
  change |Real.sin (2*π*i.val/↑(6:ℕ))| ≤ 0.87 ∧
    |Real.cos (2*π*i.val/↑(6:ℕ))|+0.57*|Real.sin (2*π*i.val/↑(6:ℕ))| ≤ 1
  have rt : Real.sqrt 3 ≤ 1.74 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have bound : |Real.sin (π/3)| ≤ 0.87 ∧ |Real.cos (π/3)|+0.57*|Real.sin (π/3)| ≤ 1 := by
    rw [Real.sin_pi_div_three,Real.cos_pi_div_three,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 2),
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    constructor <;> linarith
  have eq : 2*π*i.val/↑(6:ℕ) = π*i.val/3 := by push_cast; ring
  rw [eq]
  fin_cases i
  · norm_num
  · simpa using bound
  · rw [show π*↑((⟨2,by decide⟩:Fin 6).val)/3 = π-π/3 by norm_num; ring,
      Real.sin_pi_sub,Real.cos_pi_sub,abs_neg]
    exact bound
  · rw [show π*↑((⟨3,by decide⟩:Fin 6).val)/3 = π by norm_num]
    norm_num
  · rw [show π*↑((⟨4,by decide⟩:Fin 6).val)/3 = π/3+π by norm_num; ring,
      Real.sin_add_pi,Real.cos_add_pi,abs_neg,abs_neg]
    exact bound
  · rw [show π*↑((⟨5,by decide⟩:Fin 6).val)/3 = -(π/3)+2*π by norm_num; ring,
      Real.sin_add_two_pi,Real.cos_add_two_pi,Real.sin_neg,Real.cos_neg,abs_neg]
    exact bound

theorem hexArea : volume (regularPolygon 6) < ENNReal.ofReal 3 := by
  let R (r a b : ℝ) := {p : P | -r ≤ p 0 ∧ p 0 ≤ r ∧ a ≤ p 1 ∧ p 1 ≤ b}
  let S := R 1 (-0.29) 0.29
  let U := R 0.835 0.29 0.58
  let V := R 0.835 (-0.58) (-0.29)
  let W := R 0.67 0.58 0.87
  let T := R 0.67 (-0.87) (-0.58)
  have sub : regularPolygon 6 ⊆ S ∪ U ∪ V ∪ W ∪ T := by
    intro p hp
    obtain ⟨y,b⟩ := hexBoundary hp
    have hx := le_abs_self (p 0)
    have hx' := neg_le_abs (p 0)
    have hy := le_abs_self (p 1)
    have hy' := neg_le_abs (p 1)
    simp only [mem_union]
    by_cases w : 0.58 ≤ p 1
    · left; right; unfold W R; exact ⟨by linarith,by linarith,w,by linarith⟩
    by_cases t : p 1 ≤ -0.58
    · right; unfold T R; exact ⟨by linarith,by linarith,by linarith,t⟩
    left; left
    by_cases u : 0.29 ≤ p 1
    · left; right; unfold U R; exact ⟨by linarith,by linarith,u,by linarith⟩
    by_cases v : p 1 ≤ -0.29
    · right; unfold V R; exact ⟨by linarith,by linarith,by linarith,v⟩
    left; left; unfold S R
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  have add : volume (S ∪ U ∪ V ∪ W ∪ T) ≤ volume S + volume U + volume V + volume W + volume T := by
    apply (measure_union_le _ _).trans; apply add_le_add_left
    apply (measure_union_le _ _).trans; apply add_le_add_left
    apply (measure_union_le _ _).trans; apply add_le_add_left
    exact measure_union_le _ _
  apply lt_of_le_of_lt ((measure_mono sub).trans add)
  unfold S U V W T R
  simp only [volumeRect]
  apply (ENNReal.toReal_lt_toReal (by finiteness) (by finiteness)).mp
  simp (disch := finiteness) only [ENNReal.toReal_add,ENNReal.toReal_mul]
  norm_num [ENNReal.toReal_ofReal]

theorem squareAreaHex {s : ℝ} (hs : 0 < s)
    (h : volume (regularPolygon 6) = volume (square s)) : s^2 < 3 := by
  have bound : volume (square s) ≤ volume (regularPolygon 6) := h.symm.le
  have eq' := bound.trans_lt hexArea
  rw [volumeSquare,←ENNReal.ofReal_pow hs.le] at eq'
  exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp eq'
end

noncomputable section
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- A point in a moved regular polygon achieving a uniquely maximizing
vertex coordinate is that vertex. -/
theorem regExtreme (g : P ≃ᵢ P) (i : ZMod n) (p : P)
    (hp : p ∈ g '' regularPolygon n) (a : Fin 2) (u : ℝ)
    (maxi : ∀ j : ZMod n, j ≠ i → u * g (vertex n j.val) a < u * g (vertex n i.val) a)
    (lower : u * g (vertex n i.val) a ≤ u * p a) :
    g (vertex n i.val) = p := by
  let v := g (vertex n i.val)
  let T := {z : P | u * z a < u * v a ∨ z=v}
  have conv : Convex ℝ T := by
    intro x hx y hy r t hr ht rt
    by_cases zero : r=0
    · have eq : t=1 := by linarith
      simpa only [zero,eq,zero_smul,one_smul,zero_add] using hy
    by_cases z : t=0
    · have eq : r=1 := by linarith
      simpa only [z,eq,zero_smul,one_smul,add_zero] using hx
    have pos := lt_of_le_of_ne hr (Ne.symm zero)
    have pos' := lt_of_le_of_ne ht (Ne.symm z)
    change u*(r*x a+t*y a) < u*v a ∨ r • x+t • y = v
    rcases hx with hx|hx <;> rcases hy with hy|hy
    · left; linarith only [mul_lt_mul_of_pos_left hx pos,mul_lt_mul_of_pos_left hy pos',
        congrArg (fun w : ℝ => w*(u*v a)) rt]
    · left; rw [hy]; linarith only [mul_lt_mul_of_pos_left hx pos,
        congrArg (fun w : ℝ => w*(u*v a)) rt]
    · left; rw [hx]; linarith only [mul_lt_mul_of_pos_left hy pos',
        congrArg (fun w : ℝ => w*(u*v a)) rt]
    · right; rw [hx,hy,←add_smul,rt,one_smul]
  have sub : g '' regularPolygon n ⊆ T := by
    let f := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    change f '' convexHull ℝ (range fun j : Fin n => vertex n j.val) ⊆ T
    rw [f.image_convexHull]
    apply convexHull_min _ conv
    rintro _ ⟨_,⟨j,rfl⟩,rfl⟩
    let k := (j.val:ZMod n)
    have eq : vertex n j.val = vertex n k.val := by
      unfold k; rw [ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]
    change f (vertex n j.val) ∈ T
    rw [eq]
    by_cases h : k=i
    · right; rw [h]; rfl
    · exact .inl (maxi k h)
  have out := sub hp
  exact ((show u*p a < u*v a ∨ p=v from out).resolve_left (not_lt_of_ge lower)).symm

theorem minChord (hn : 6 ≤ n) (i j : ZMod n) (ne : j ≠ i) :
    2-2*Real.cos (2*π/n) ≤ dist (vertex n i.val) (vertex n j.val)^2 := by
  let d := (i-j).val
  have hd : d < n := ZMod.val_lt _
  have nz : 1 ≤ d := by
    by_contra! h
    have eq : ((i-j):ZMod n) = 0 := by
      apply ZMod.val_injective n
      change d=(0:ZMod n).val; rw [ZMod.val_zero]; omega
    exact ne (sub_eq_zero.mp eq).symm
  have shift : j+(d:ZMod n)=i := by simp [d]
  have e := cyclicChord j d hd.le
  rw [shift] at e
  have pn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  let t := 2*π*d/n
  have l : 2*π/n ≤ t := by
    unfold t; apply div_le_div_of_nonneg_right _ pn.le
    exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast nz)
  have r : t ≤ 2*π-2*π/n := by
    have h : (d:ℝ)+1 ≤ n := by exact_mod_cast hd
    unfold t; field_simp
    linarith only [h]
  have bound : Real.cos t ≤ Real.cos (2*π/n) := by
    rcases le_or_gt t π with h|h
    · exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) h l
    · rw [←Real.cos_sub_two_pi t,←Real.cos_neg (t-2*π)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith) (by linarith)
  rw [e]; unfold t at bound; linarith only [bound]

theorem almostOpp {n m : ℕ} [NeZero n] (hn : n=2*m) (i : ZMod n)
    (d : ℕ) (lo : m-1 ≤ d) (up : d+(m-1) ≤ n) :
    2+2*Real.cos (2*π/n) ≤ dist (vertex n (i+(d:ZMod n)).val) (vertex n i.val)^2 := by
  have pn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  rw [cyclicChord i d (by omega)]
  have l : (n:ℝ) ≤ 2*d+2 := by exact_mod_cast (show n ≤ 2*d+2 by omega)
  have r : 2*(d:ℝ) ≤ n+2 := by exact_mod_cast (show 2*d ≤ n+2 by omega)
  let t := 2*π*d/n
  have b : |t-π| ≤ 2*π/n := by
    rw [abs_le]
    constructor <;> unfold t <;> field_simp <;>
      linarith only [l,r]
  have u : 2*π/n ≤ π := by
    have q : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by have := NeZero.pos n; omega)
    apply (div_le_iff₀ pn).mpr; linarith only [mul_le_mul_of_nonneg_left q Real.pi_pos.le]
  have hh := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) u b
  rw [Real.cos_abs,Real.cos_sub_pi] at hh
  unfold t at hh; linarith only [hh]

theorem sideCap (hn : 6 ≤ n) (A : Finset (ZMod n)) (X Y : ZMod n → ℝ)
    (s a b : ℝ)
    (_inside : ∀ i ∈ A, 0 ≤ X i ∧ X i ≤ s)
    (radius : ∀ i, (X i-a)^2+(Y i-b)^2=1)
    (metric : ∀ i j, dist (vertex n i.val) (vertex n j.val)^2=(X i-X j)^2+(Y i-Y j)^2)
    (noExtreme : ∀ i ∈ A, (∀ j, j ≠ i → X j < X i) ∨ (∀ j, j ≠ i → X i < X j) → False)
    (r : ℝ) (hr : 0<r) (eq : r^2=2+2*Real.cos (2*π/n))
    (i : ZMod n) (hi : i ∈ A) : -r ≤ 2*(X i-a) ∧ 2*(X i-a) ≤ r := by
  have close (j : ZMod n) (ne : j ≠ i) : (X i-a+(X j-a))^2 ≤ r^2 := by
    have d := minChord hn i j ne
    rw [metric] at d
    linarith only [radius i,radius j,eq,d,sq_nonneg (Y i-b+(Y j-b))]
  constructor
  · by_contra! h
    apply noExtreme i hi; right
    intro j ne
    by_contra! bad
    nlinarith only [close j ne,h,bad,hr]
  · by_contra! h
    apply noExtreme i hi; left
    intro j ne
    by_contra! bad
    nlinarith only [close j ne,h,bad,hr]
end

noncomputable section
variable {n : ℕ} [NeZero n]

/-- At each vertex the two adjacent chords meet at an obtuse angle. -/
theorem regObtuse (hn : 5 ≤ n) (i : ZMod n) :
    ∃ j k : ZMod n, dist (vertex n j.val) (vertex n i.val)^2 + dist (vertex n k.val) (vertex n i.val)^2 <
      dist (vertex n j.val) (vertex n k.val)^2 := by
  refine ⟨i+1,i-1,?_⟩
  have a := cyclicChord i 1 (by omega)
  have b := cyclicChord (i-1) 1 (by omega)
  have c := cyclicChord (i-1) 2 (by omega)
  rw [Nat.cast_one] at a b
  rw [sub_add_cancel,dist_comm] at b
  rw [show i-1+(↑(2:ℕ):ZMod n)=i+1 by push_cast; ring] at c
  rw [a,b,c,show 2*π*↑(2:ℕ)/n=2*(2*π*↑(1:ℕ)/n) by norm_num; ring,Real.cos_two_mul]
  let t := 2*π*↑(1:ℕ)/n
  have l : 0 < t := by unfold t; positivity
  have bnd : (5:ℝ) ≤ n := by exact_mod_cast hn
  have r : t ≤ 1.3 := by
    unfold t; apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    norm_num; linarith [Real.pi_lt_d2]
  have low : 0 < Real.cos t := by nlinarith only [Real.one_sub_sq_div_two_le_cos (x:= t),l,r]
  have high : Real.cos t < 1 := by
    have hh := Real.cos_le_one_sub_mul_cos_sq (show |t| ≤ π by rw [abs_of_pos l]; linarith [Real.pi_gt_three])
    have prod : 0 < 2/π^2*t^2 := by positivity
    linarith
  change 2-2*Real.cos t+(2-2*Real.cos t)<2-2*(2*Real.cos t^2-1)
  nlinarith only [mul_pos low (sub_pos.mpr high)]

theorem doubleCorner (hn : 5 ≤ n) {s : ℝ} (g h : P ≃ᵢ P)
    (cover : ∀ z ∈ regularPolygon n, g z ∈ square s ∨ h z ∈ square s)
    (i : ZMod n) (corner : ∀ a : Fin 2, g (vertex n i.val) a = 0 ∨ g (vertex n i.val) a = s) :
    h (vertex n i.val) ∈ square s := by
  by_contra miss
  obtain ⟨j,k,distances⟩ := regObtuse hn i
  have dir (r : ZMod n) (a : Fin 2) := cornerDirection g h cover _ (regMem i) miss _ (regMem r) a
  have pos (a : Fin 2) : 0 ≤ (g (vertex n j.val) a-g (vertex n i.val) a)*(g (vertex n k.val) a-g (vertex n i.val) a) := by
    rcases corner a with l|r
    · rw [l,sub_zero,sub_zero]
      exact mul_nonneg ((dir j a).1 l) ((dir k a).1 l)
    · rw [r]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ((dir j a).2 r)) (sub_nonpos.mpr ((dir k a).2 r))
  rw [←g.dist_eq (vertex n j.val) (vertex n i.val),←g.dist_eq (vertex n k.val) (vertex n i.val),
    ←g.dist_eq (vertex n j.val) (vertex n k.val),dist_sq,dist_sq,dist_sq] at distances
  linarith only [pos 0,pos 1,distances]

theorem cornerFar {s : ℝ} (hs : 0<s) (big : 2<s^2) (p x y : P)
    (cov : ∀ q ∈ square s, dist q x ≤ 1 ∨ dist q y ≤ 1)
    (corner : ∀ a : Fin 2, p a=0 ∨ p a=s) (near : dist p x=1) :
    1 < dist p y := by
  let q : P := !₂[s-p 0,s-p 1]
  have comp (a : Fin 2) : 0 ≤ s-p a ∧ s-p a ≤ s := by
    rcases corner a with l|l <;> rw [l] <;> constructor <;> linarith
  have inq : q ∈ square s := ⟨(comp 0).1,(comp 0).2,comp 1⟩
  have far : 4 < dist p q ^ 2 := by
    rw [dist_sq]
    change 4 < (p 0-(s-p 0))^2 + (p 1-(s-p 1))^2
    rcases corner 0 with l|l <;> rcases corner 1 with r|r <;> rw [l,r] <;> nlinarith
  by_contra! h
  have small : dist p q ≤ 2 := by
    rcases cov _ inq with left|right
    · linarith only [near,left,dist_triangle_right p q x]
    · linarith only [h,right,dist_triangle_right p q y]
  nlinarith only [small,far,dist_nonneg (x:=p) (y:=q)]

/-- A point on a radius just inside a corner stays strictly inside the
square when the image of the centre is in its interior. -/
theorem radialOpen {s t : ℝ} (g : P ≃ᵢ P) (v : P)
    (inside : g v ∈ square s) (inward : ∀ a : Fin 2, 0 < g 0 a ∧ g 0 a < s)
    (lt : 0<t) (ut : t<1) : g ((1-t) • v + t • (0:P)) ∈ interior (square s) := by
  let p := g ((1-t) • v + t • (0:P))
  have eq : p = (1-t) • g v + t • g 0 := by
    let f := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    have ee := f.apply_lineMap v 0 t
    rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module] at ee
    exact ee
  have strict (a : Fin 2) : 0 < p a ∧ p a < s := by
    have w : 0 ≤ g v a ∧ g v a ≤ s := by
      obtain ⟨a0,a1,b0,b1⟩ := inside
      fin_cases a
      · exact ⟨a0,a1⟩
      · exact ⟨b0,b1⟩
    rw [eq]
    change 0 < (1-t)*g v a + t*g 0 a ∧ (1-t)*g v a + t*g 0 a < s
    exact ⟨add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ut.le) w.1) (mul_pos lt (inward a).1),
      by nlinarith only [mul_pos lt (sub_pos.mpr (inward a).2),
        mul_nonneg (sub_nonneg.mpr ut.le) (sub_nonneg.mpr w.2)]⟩
  have c (a : Fin 2) : Continuous (fun z : P => z a) := by fun_prop
  apply mem_interior_iff_mem_nhds.mpr
  have evo (a : Fin 2) : ∀ᶠ z : P in 𝓝 p, 0 < z a ∧ z a < s :=
    ((c a).tendsto p).eventually (Ioo_mem_nhds (strict a).1 (strict a).2)
  exact ((evo 0).and (evo 1)).mono fun _ hz => ⟨hz.1.1.le,hz.1.2.le,hz.2.1.le,hz.2.2.le⟩


/-- Two target interiors whose only possible source is the same point.
The strict inequalities ensure this obstruction persists locally. -/
def collision (s : ℝ) (g : Fin 2 → P ≃ᵢ P) (x : P) :=
    (g 0 x ∈ interior (square s) ∧ 1 < dist (g 0 x) (g 1 0)) ∧
    (g 1 x ∈ interior (square s) ∧ 1 < dist (g 1 x) (g 0 0))

theorem radialCollision {s : ℝ} (g : Fin 2 → P ≃ᵢ P)
    (none : ¬∃ x, collision s g x)
    (v : P) (inside : ∀ j, g j v ∈ square s)
    (inward : ∀ j, ∀ a : Fin 2, 0 < g j 0 a ∧ g j 0 a < s)
    (far : ∀ j k, j ≠ k → 1 < dist (g j v) (g k 0)) : False := by
  let z (t : ℝ) := (1-t) • v + t • (0:P)
  have ev (j k : Fin 2) (ne : j ≠ k) : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < dist (g j (z t)) (g k 0) := by
    have cont : Continuous (fun t => dist (g j (z t)) (g k 0)) := by
      unfold z; fun_prop
    have w : 1 < dist (g j (z 0)) (g k 0) := by simpa [z] using far j k ne
    exact (cont.continuousWithinAt).eventually (lt_mem_nhds w)
  have lo : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have up : ∀ᶠ t in 𝓝[>] (0:ℝ), t<1 := (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,l,u,f,r⟩ := (lo.and (up.and ((ev 0 1 (by decide)).and (ev 1 0 (by decide))))).exists

  exact none ⟨z t,⟨radialOpen _ _ (inside 0) (inward 0) l u,f⟩,
    ⟨radialOpen _ _ (inside 1) (inward 1) l u,r⟩⟩
end

noncomputable section
variable {n : ℕ} [NeZero n]

theorem nearOpposite (hn : 5 ≤ n) (i : ZMod n) (d : ℕ)
    (lo : n/2 ≤ d) (up : d+n/2 ≤ n) :
    3.6 < dist (vertex n (i+(d:ZMod n)).val) (vertex n i.val)^2 := by
  rw [cyclicChord i d (by omega)]
  have pn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have n5 : (5:ℝ) ≤ n := by exact_mod_cast hn
  let t := 2*π*d/n
  have d1 : (n:ℝ) ≤ 2*(d:ℝ)+1 := by exact_mod_cast (show n ≤ 2*d+1 by omega)
  have d2 : 2*(d:ℝ) ≤ n+1 := by exact_mod_cast (show 2*d ≤ n+1 by omega)
  have aux : π ≤ 0.63*(n:ℝ) := by linarith [Real.pi_lt_d2]
  have rad : (t-π)^2 ≤ (0.63:ℝ)^2 := by
    apply sq_le_sq'
    · unfold t; field_simp; linarith only [aux,mul_le_mul_of_nonneg_left d1 Real.pi_pos.le]
    · unfold t; field_simp; linarith only [aux,mul_le_mul_of_nonneg_left d2 Real.pi_pos.le]
  have w := Real.one_sub_sq_div_two_le_cos (x:=t-π)
  rw [Real.cos_sub_pi] at w
  change 3.6 < 2-2*Real.cos t
  linarith only [rad,w]

omit [NeZero n] in
theorem spacingWidth {m : ℕ} (hn : 5 ≤ n) (even : n=2*m) {s : ℝ} (cap : 5*s^2≤16)
    (hex : n=6 → s^2 < 3) : s^2 < 2+2*Real.cos (2*π/n) := by
  by_cases six : n=6
  · have eq : 2*π/(n:ℝ)=π/3 := by rw [six]; norm_num; ring
    rw [eq,Real.cos_pi_div_three]; linarith only [hex six]
  have lim : (8:ℝ) ≤ n := by exact_mod_cast (show 8 ≤ n by omega)
  have th : 2*π/n ≤ π/4 := by
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    linarith only [mul_le_mul_of_nonneg_left lim Real.pi_pos.le]
  have bound := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos]) th
  rw [Real.cos_pi_div_four] at bound
  have sq : 1.4 < Real.sqrt 2 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg (2:ℝ)]
  linarith only [cap,bound,sq]

/-- At most half the vertices survive the corner test. Equality forces
a unique extremum in the direction parallel to the covered side. -/
theorem coreSide (hn : 5 ≤ n) (A : Finset (ZMod n))
    (X Y : ZMod n → ℝ) (s a b : ℝ)
    (hs : 0 < s) (cap : 5*s^2 ≤ 16) (big : 2 < s^2) (hex : n=6 → s^2 < 3)
    (inside : ∀ i ∈ A, 0 ≤ X i ∧ X i ≤ s ∧ 0 ≤ Y i ∧ Y i ≤ s)
    (radius : ∀ i, (X i-a)^2+(Y i-b)^2=1)
    (metric : ∀ i j, dist (vertex n i.val) (vertex n j.val)^2=(X i-X j)^2+(Y i-Y j)^2)
    (left : (0-a)^2+b^2 ≤ 1) (right : (s-a)^2+b^2 ≤ 1)
    (exclude : ∀ i ∈ A, (X i=0 ∨ X i=s) → Y i=0 → 0<a → a<s → 0<b → b<s → False) :
    2*A.card ≤ n ∧ (2*A.card=n → ∃ i ∈ A,
      (∀ j, j ≠ i → X j < X i) ∨ (∀ j, j ≠ i → X i < X j)) := by
  have upper (i : ZMod n) (hi : i ∈ A) : b ≤ Y i := by
    by_contra! lower
    obtain ⟨l,r,y,_⟩ := inside i hi
    have cp := lowerContact l r y left right (radius i) lower
    have one : 1 < s := by nlinarith only [big,hs]
    apply exclude i hi cp.1 cp.2
    · nlinarith only [one,right,sq_nonneg b]
    · nlinarith only [one,left,sq_nonneg b]
    · exact lt_of_le_of_lt y lower
    · nlinarith only [one,left,sq_nonneg (0-a)]
  have ord (u : ZMod n) (hu : u ∈ A) (v : ZMod n) (hv : v ∈ A) (le : X v ≤ X u) :
      dist (vertex n u.val) (vertex n v.val)^2 ≤ 2*s := by
    have w : X u-a-(X v-a) ≤ s := by linarith only [(inside u hu).2.1,(inside v hv).1]
    have bd := arcWidth (radius u) (radius v)
      (sub_nonneg.mpr (upper u hu)) (sub_nonneg.mpr (upper v hv))
      (sub_le_sub_right le a)
      (show -(2:ℝ) ≤ 2*(X v-a) by nlinarith only [radius v,sq_nonneg (Y v-b)])
      (show 2*(X u-a) ≤ (2:ℝ) by nlinarith only [radius u,sq_nonneg (Y u-b)]) w (by norm_num)
    rw [metric]; linarith only [bd]
  constructor
  · by_contra! many
    obtain ⟨i,hi,d,lo,up,hj⟩ := cyclicGap A (n/2) (by omega) (by omega)
    have far := nearOpposite hn i d lo up
    let j := i+(d:ZMod n)
    have close : dist (vertex n j.val) (vertex n i.val)^2 ≤ 2*s := by
      rcases le_total (X j) (X i) with l|l
      · rw [dist_comm]; exact ord i hi j hj l
      · exact ord j hj i hi l
    have slim : 2*s ≤ 3.6 := by nlinarith only [cap]
    exact (not_lt_of_ge (close.trans slim)) far
  · intro eq
    by_contra neg
    have noExtreme (i : ZMod n) (hi : i ∈ A)
        (e : (∀ j, j ≠ i → X j < X i) ∨ (∀ j, j ≠ i → X i < X j)) : False :=
      neg ⟨i,hi,e⟩
    let r := Real.sqrt (2+2*Real.cos (2*π/n))
    have r2 := spacingWidth hn eq.symm cap hex
    have pos : 0 < 2+2*Real.cos (2*π/n) := lt_of_le_of_lt (sq_nonneg _) r2
    have hr : 0 < r := Real.sqrt_pos.mpr pos
    have sq : r^2=2+2*Real.cos (2*π/n) := Real.sq_sqrt pos.le
    have slim : s < r := by nlinarith only [hs,hr,sq,r2]
    have width := sideCap (show 6≤n by omega) A X Y s a b
      (fun i hi => ⟨(inside i hi).1,(inside i hi).2.1⟩) radius metric noExtreme r hr sq
    have order (u : ZMod n) (hu : u ∈ A) (v : ZMod n) (hv : v ∈ A) (le : X v ≤ X u) :
        dist (vertex n u.val) (vertex n v.val)^2 ≤ r*s := by
      have w : X u-a-(X v-a) ≤ s := by linarith only [(inside u hu).2.1,(inside v hv).1]
      have bd := arcWidth (radius u) (radius v)
        (sub_nonneg.mpr (upper u hu)) (sub_nonneg.mpr (upper v hv))
        (sub_le_sub_right le a) (width v hv).1 (width u hu).2 w hr.le
      rw [metric]; linarith only [bd]
    obtain ⟨i,hi,d,lo,up,hj⟩ := cyclicGap A (A.card-1) (by omega) (by omega)
    have far := almostOpp eq.symm i d lo up
    let j := i+(d:ZMod n)
    have close : dist (vertex n j.val) (vertex n i.val)^2 ≤ r*s := by
      rcases le_total (X j) (X i) with l|l
      · rw [dist_comm]; exact order i hi j hj l
      · exact order j hj i hi l
    nlinarith only [close,far,sq,mul_pos hr (sub_pos.mpr slim)]

theorem coreCount (hn : 5 ≤ n) {s : ℝ} (hs : 0 < s) (cap : 5*s^2 ≤ 16) (big : 2 < s^2) (hex : n=6 → s^2 < 3)
    (g : Fin 2 → P ≃ᵢ P) (cov : ∀ p ∈ square s, ∃ i : Fin 2, dist p (g i 0) ≤ 1 ∧ p ∈ g i '' regularPolygon n)
    (j : Fin 2) (A : Finset (ZMod n)) (inside : ∀ i ∈ A, g j (vertex n i.val) ∈ square s)
    (excluded : ∀ i ∈ A, (g j (vertex n i.val) 0=0 ∨ g j (vertex n i.val) 0=s) →
      (g j (vertex n i.val) 1=0 ∨ g j (vertex n i.val) 1=s) →
      (0 < g j 0 0 ∧ g j 0 0 < s) → (0 < g j 0 1 ∧ g j 0 1 < s) → False) :
    2*A.card ≤ n ∧ (2*A.card=n → ∃ i ∈ A, ∀ t : Fin 2, g j (vertex n i.val) t=0 ∨ g j (vertex n i.val) t=s) := by
  obtain ⟨a,ha,pa⟩ := cov !₂[0,0] ⟨le_rfl,hs.le,le_rfl,hs.le⟩
  obtain ⟨b,hb,pb⟩ := cov !₂[s,0] ⟨hs.le,le_rfl,le_rfl,hs.le⟩
  obtain ⟨c,hc,pc⟩ := cov !₂[0,s] ⟨le_rfl,hs.le,hs.le,le_rfl⟩
  obtain ⟨d,hd,pd⟩ := cov !₂[s,s] ⟨hs.le,le_rfl,hs.le,le_rfl⟩
  have diff {p q : P} {i j : Fin 2} (hp : dist p (g i 0) ≤ 1)
      (hq : dist q (g j 0) ≤ 1) (far : dist p q ^ 2 > 4) : i ≠ j := by
    rintro rfl
    have hu := dist_triangle_right p q (g i 0)
    have h' : dist p q ≤ 2 := by linarith
    nlinarith [dist_nonneg (x := p) (y := q)]
  have ad := diff ha hd (by rw [dist_sq]; change (0-s)^2+(0-s)^2>4; nlinarith)
  have bc := diff hb hc (by rw [dist_sq]; change (s-0)^2+(0-s)^2>4; nlinarith)
  have side : (a=j ∧ b=j) ∨ (c=j ∧ d=j) ∨ (a=j ∧ c=j) ∨ (b=j ∧ d=j) := by omega
  have corn {x y : ℝ} (h : dist (!₂[x,y]:P) (g j 0) ≤ 1) :
      (x-g j 0 0)^2 + (y-g j 0 1)^2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ dist_nonneg h 2
    rw [dist_sq,one_pow] at hsq
    exact hsq
  let X (i : ZMod n) := g j (vertex n i.val) 0
  let Y (i : ZMod n) := g j (vertex n i.val) 1
  have rad (i : ZMod n) : (X i-g j 0 0)^2+(Y i-g j 0 1)^2=1 := regRadius (g j) i
  have mt (i k : ZMod n) : dist (vertex n i.val) (vertex n k.val)^2=(X i-X k)^2+(Y i-Y k)^2 := by
    rw [←(g j).dist_eq (vertex n i.val) (vertex n k.val),dist_sq]
  have liftSide (q : Fin 2) (l r : P) (hl : l ∈ g j '' regularPolygon n)
      (hr : r ∈ g j '' regularPolygon n) (lq : l q = 0) (rq : r q = s)
      (cl : ∀ t : Fin 2, l t=0 ∨ l t=s) (cr : ∀ t : Fin 2, r t=0 ∨ r t=s)
      (bounds : 2*A.card ≤ n ∧ (2*A.card=n → ∃ i ∈ A,
        (∀ k, k ≠ i → g j (vertex n k.val) q < g j (vertex n i.val) q) ∨
        (∀ k, k ≠ i → g j (vertex n i.val) q < g j (vertex n k.val) q))) :
      2*A.card ≤ n ∧ (2*A.card=n → ∃ i ∈ A, ∀ t : Fin 2, g j (vertex n i.val) t=0 ∨ g j (vertex n i.val) t=s) := by
    refine ⟨bounds.1,fun e => ?_⟩
    obtain ⟨i,hi,ex⟩ := bounds.2 e
    have range : 0 ≤ g j (vertex n i.val) q ∧ g j (vertex n i.val) q ≤ s := by
      obtain ⟨x0,xs,y0,ys⟩ := inside i hi
      fin_cases q
      · exact ⟨x0,xs⟩
      · exact ⟨y0,ys⟩
    refine ⟨i,hi,?_⟩
    rcases ex with h|h
    · have eq := regExtreme (g j) i r hr q 1 (fun k hk => by linarith only [h k hk])
        (by linarith only [range.2,rq])
      rw [eq]; exact cr
    · have eq := regExtreme (g j) i l hl q (-1) (fun k hk => by linarith only [h k hk])
        (by linarith only [range.1,lq])
      rw [eq]; exact cl
  have corners (x y : ℝ) (lx : x=0 ∨ x=s) (ly : y=0 ∨ y=s) :
      ∀ t : Fin 2, (!₂[x,y]:P) t=0 ∨ (!₂[x,y]:P) t=s := by
    intro t; fin_cases t
    · exact lx
    · exact ly
  have c0 : (0:ℝ)=0 ∨ (0:ℝ)=s := .inl rfl
  have cs : s=0 ∨ s=s := .inr rfl
  rcases side with ⟨ea,eb⟩|⟨ec,ed⟩|⟨ea,ec⟩|⟨eb,ed⟩
  · rw [ea] at ha pa; rw [eb] at hb pb
    apply liftSide 0 _ _ pa pb rfl rfl (corners _ _ c0 c0) (corners _ _ cs c0)
    refine coreSide hn A X Y s (g j 0 0) (g j 0 1) hs cap big hex inside rad mt
      (by linarith only [corn ha]) (by linarith only [corn hb]) ?_
    intro i hi hx hy l r u v
    exact excluded i hi hx (.inl hy) ⟨l,r⟩ ⟨u,v⟩
  · rw [ec] at hc pc; rw [ed] at hd pd
    apply liftSide 0 _ _ pc pd rfl rfl (corners _ _ c0 cs) (corners _ _ cs cs)
    refine coreSide hn A X (fun i => s-Y i) s (g j 0 0) (s-g j 0 1) hs cap big hex ?_ ?_ ?_
      (by linarith only [corn hc]) (by linarith only [corn hd]) ?_
    · intro i hi; obtain ⟨x0,xs,y0,ys⟩ := inside i hi
      exact ⟨x0,xs,sub_nonneg.mpr ys,sub_le_self _ y0⟩
    · intro i; linarith only [rad i]
    · intro i k; linarith only [mt i k]
    · intro i hi hx hy l r u v
      exact excluded i hi hx (.inr (by linarith only [hy])) ⟨l,r⟩ ⟨by linarith only [v],by linarith only [u]⟩
  · rw [ea] at ha pa; rw [ec] at hc pc
    apply liftSide 1 _ _ pa pc rfl rfl (corners _ _ c0 c0) (corners _ _ c0 cs)
    refine coreSide hn A Y X s (g j 0 1) (g j 0 0) hs cap big hex ?_ ?_ ?_
      (by linarith only [corn ha]) (by linarith only [corn hc]) ?_
    · intro i hi; obtain ⟨x0,xs,y0,ys⟩ := inside i hi; exact ⟨y0,ys,x0,xs⟩
    · intro i; linarith only [rad i]
    · intro i k; linarith only [mt i k]
    · intro i hi hy hx l r u v
      exact excluded i hi (.inl hx) hy ⟨u,v⟩ ⟨l,r⟩
  · rw [eb] at hb pb; rw [ed] at hd pd
    apply liftSide 1 _ _ pb pd rfl rfl (corners _ _ cs c0) (corners _ _ cs cs)
    refine coreSide hn A Y (fun i => s-X i) s (g j 0 1) (s-g j 0 0) hs cap big hex ?_ ?_ ?_
      (by linarith only [corn hb]) (by linarith only [corn hd]) ?_
    · intro i hi; obtain ⟨x0,xs,y0,ys⟩ := inside i hi
      exact ⟨y0,ys,sub_nonneg.mpr xs,sub_le_self _ x0⟩
    · intro i; linarith only [rad i]
    · intro i k; linarith only [mt i k]
    · intro i hi hy hx l r u v
      exact excluded i hi (.inr (by linarith only [hx])) hy ⟨by linarith only [v],by linarith only [u]⟩ ⟨l,r⟩

theorem noPairCover (hn : 5 ≤ n) {s : ℝ} (hs : 0<s) (big : 2<s^2)
    (hex : n=6 → s^2<3) (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon n) (hB : (⋃ i,g i '' C i) = square s)
    (none : ¬∃ x, collision s g x) : False := by
  have cap := two_cover_side hs g C hA hB
  have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩; exact (vertex_dist n j).le
  have cov (p : P) (hp : p ∈ square s) : ∃ i : Fin 2, dist p (g i 0) ≤ 1 ∧ p ∈ g i '' regularPolygon n := by
    rw [← hB] at hp
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hp
    refine ⟨i, ?_,z,by rw [← hA]; exact mem_iUnion.mpr ⟨i,hz⟩,rfl⟩
    rw [(g i).dist_eq]
    exact disk (by rw [← hA]; exact mem_iUnion.mpr ⟨i,hz⟩)
  have cover (z : P) (hz : z ∈ regularPolygon n) : g 0 z ∈ square s ∨ g 1 z ∈ square s := by
    rw [←hA] at hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    have mem : g j z ∈ square s := by rw [←hB]; exact mem_iUnion.mpr ⟨j,z,hj,rfl⟩
    fin_cases j
    · exact .inl mem
    · exact .inr mem
  let bad (j : Fin 2) (i : ZMod n) :=
    (∀ a : Fin 2, g j (vertex n i.val) a=0 ∨ g j (vertex n i.val) a=s) ∧
    (∀ a : Fin 2, 0 < g j 0 a ∧ g j 0 a < s)
  let A (j : Fin 2) := Finset.univ.filter (fun i : ZMod n => g j (vertex n i.val) ∈ square s ∧ ¬ bad j i)
  have count (j : Fin 2) : 2*(A j).card ≤ n ∧ (2*(A j).card=n →
      ∃ i ∈ A j, ∀ t : Fin 2, g j (vertex n i.val) t=0 ∨ g j (vertex n i.val) t=s) := by
    apply coreCount hn hs cap big hex g cov j (A j) (fun _ h => (Finset.mem_filter.mp h).2.1)
    intro i hi x y l r
    apply (Finset.mem_filter.mp hi).2.2
    constructor
    · intro a; fin_cases a
      · exact x
      · exact y
    · intro a; fin_cases a
      · exact l
      · exact r
  have both : (Finset.univ : Finset (ZMod n)) ⊆ A 0 ∪ A 1 := by
    intro i _
    by_contra h'
    have h0 : g 0 (vertex n i.val) ∈ square s → bad 0 i := by
      intro hi; by_contra e
      exact h' (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,e⟩)))
    have h1 : g 1 (vertex n i.val) ∈ square s → bad 1 i := by
      intro hi; by_contra e
      exact h' (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,e⟩)))
    have mem : ∀ j, g j (vertex n i.val) ∈ square s := by
      have pair : g 0 (vertex n i.val) ∈ square s ∧ g 1 (vertex n i.val) ∈ square s := by
        rcases cover _ (regMem i) with l|r
        · exact ⟨l,doubleCorner (by omega) _ _ cover i (h0 l).1⟩
        · exact ⟨doubleCorner (by omega) _ _ (fun z hz => (cover z hz).symm) i (h1 r).1,r⟩
      intro j; fin_cases j
      · exact pair.1
      · exact pair.2
    have flagged (j : Fin 2) : bad j i := by
      fin_cases j
      · exact h0 (mem 0)
      · exact h1 (mem 1)
    apply radialCollision g none (vertex n i.val) mem (fun j => (flagged j).2)
    intro j k ne
    apply cornerFar hs big _ _ _ _ (flagged j).1
    · rw [(g j).dist_eq]; exact vertex_dist _ _
    · intro q hq; obtain ⟨l,hl,_⟩ := cov q hq
      rcases (show l=j ∨ l=k by omega) with rfl|rfl
      · exact .inl hl
      · exact .inr hl
  have low := Finset.card_le_card both
  rw [Finset.card_univ,ZMod.card] at low
  have card := Finset.card_union_add_card_inter (A 0) (A 1)
  have a := (count 0).1
  have b := (count 1).1
  obtain ⟨i,hi,ci⟩ := (count 0).2 (by omega)
  obtain ⟨k,hk,ck⟩ := (count 1).2 (by omega)
  have hother := doubleCorner hn _ _ cover i ci
  have present : i ∈ A 1 := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,hother,?_⟩
    intro hbad
    exact (Finset.mem_filter.mp hk).2.2 ⟨ck,hbad.2⟩
  have pos := Finset.card_pos.mpr (show (A 0 ∩ A 1).Nonempty from ⟨i,Finset.mem_inter.mpr ⟨hi,present⟩⟩)
  omega
end

noncomputable section
open MeasureTheory
open scoped ENNReal

theorem triBoundary : regularPolygon 3 ⊆
    {p : P | -(0.5:ℝ) ≤ p 0 ∧ p 0 ≤ 1 ∧ |p 1| ≤ 0.58*(1-p 0)} := by
  have shape : Convex ℝ {p : P | -(0.5:ℝ) ≤ p 0 ∧ p 0 ≤ 1 ∧ |p 1| ≤ 0.58*(1-p 0)} := by
    intro x hx y hy a b ha hb eq
    obtain ⟨x1,x2,x3⟩ := hx
    obtain ⟨y1,y2,y3⟩ := hy
    have le : |a*x 1+b*y 1| ≤ a*|x 1|+b*|y 1| := by
      simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x 1) (b*y 1)
    change -0.5 ≤ a*x 0+b*y 0 ∧ a*x 0+b*y 0 ≤ 1 ∧ |a*x 1+b*y 1| ≤ 0.58*(1-(a*x 0+b*y 0))
    refine ⟨?_,?_,?_⟩
    · linarith only [eq,mul_le_mul_of_nonneg_left x1 ha,mul_le_mul_of_nonneg_left y1 hb]
    · linarith only [eq,mul_le_mul_of_nonneg_left x2 ha,mul_le_mul_of_nonneg_left y2 hb]
    · linarith only [le,eq,mul_le_mul_of_nonneg_left x3 ha,mul_le_mul_of_nonneg_left y3 hb]
  apply convexHull_min _ shape
  rintro _ ⟨i,rfl⟩
  let t := 2*π*i.val/↑(3:ℕ)
  change -0.5 ≤ Real.cos t ∧ Real.cos t ≤ 1 ∧ |Real.sin t| ≤ 0.58*(1-Real.cos t)
  have rt : Real.sqrt 3 ≤ 1.74 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  have bound : -0.5 ≤ -Real.cos (π/3) ∧ -Real.cos (π/3) ≤ 1 ∧
      |Real.sin (π/3)| ≤ 0.58*(1- -Real.cos (π/3)) := by
    rw [Real.sin_pi_div_three,Real.cos_pi_div_three,abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 3 / 2)]
    exact ⟨by linarith,by linarith,by linarith⟩
  unfold t
  fin_cases i
  · norm_num
  · rw [show 2*π*↑((⟨1,by decide⟩:Fin 3).val)/↑(3:ℕ) = π-π/3 by norm_num; ring,
      Real.sin_pi_sub,Real.cos_pi_sub]
    exact bound
  · rw [show 2*π*↑((⟨2,by decide⟩:Fin 3).val)/↑(3:ℕ) = π/3+π by norm_num; ring,
      Real.sin_add_pi,Real.cos_add_pi,abs_neg]
    exact bound

/-- Eight vertical rectangles suffice to obtain the strict area bound.
Their total area is 1.468125, below half the squared side of the triangle. -/
theorem triangleArea : volume (regularPolygon 3) < ENNReal.ofReal 1.5 := by
  let l (i : Fin 8) := (-0.5:ℝ)+3*i.val/16
  let r (i : Fin 8) := l i + 3/16
  let h (i : Fin 8) := 0.58*(1-l i)
  let R (i : Fin 8) := {p : P | l i ≤ p 0 ∧ p 0 ≤ r i ∧ -(h i) ≤ p 1 ∧ p 1 ≤ h i}
  have sub : regularPolygon 3 ⊆ ⋃ i, R i := by
    intro p hp
    obtain ⟨x0,xs,y⟩ := triBoundary hp
    have pick : ∃ i : Fin 8, l i ≤ p 0 ∧ p 0 ≤ r i := by
      by_cases a : p 0 ≤ -0.3125
      · exact ⟨0,by norm_num [l]; linarith,by norm_num [r,l]; linarith⟩
      by_cases b : p 0 ≤ -0.125
      · exact ⟨1,by norm_num [l]; linarith,by norm_num [r,l]; linarith⟩
      by_cases c : p 0 ≤ 0.0625
      · exact ⟨2,by norm_num [l]; linarith,by norm_num [r,l]; linarith⟩
      by_cases d : p 0 ≤ 0.25
      · exact ⟨3,by norm_num [l]; linarith,by norm_num [r,l]; linarith⟩
      by_cases e : p 0 ≤ 0.4375
      · exact ⟨4,by norm_num [l]; linarith,by norm_num [r,l]; linarith⟩
      by_cases f : p 0 ≤ 0.625
      · exact ⟨5,by norm_num [l]; linarith,by norm_num [r,l]; linarith⟩
      by_cases g : p 0 ≤ 0.8125
      · exact ⟨6,by norm_num [l]; linarith,by norm_num [r,l]; linarith⟩
      exact ⟨7,by norm_num [l]; linarith,by norm_num [r,l]; linarith⟩
    obtain ⟨i,lo,up⟩ := pick
    have w : |p 1| ≤ h i := by unfold h; linarith
    exact mem_iUnion.mpr ⟨i,lo,up,abs_le.mp w⟩
  apply lt_of_le_of_lt ((measure_mono sub).trans (measure_iUnion_fintype_le _ R))
  have area (i : Fin 8) :
      volume (R i) = ENNReal.ofReal ((3/16)*(2*h i)) := by
    unfold R
    rw [volumeRect,show r i-l i=3/16 by unfold r; ring,show h i- -h i=2*h i by ring,
      ←ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3/16)]
  simp_rw [area]
  rw [←ENNReal.ofReal_sum_of_nonneg (by
    intro i _
    have hi : (i.val:ℝ) ≤ 7 := by exact_mod_cast (show i.val ≤ 7 by omega)
    unfold h l; linarith)]
  apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1.5)).mpr
  norm_num [Fin.sum_univ_succ,l,h]

theorem triangleSeparated (i j : Fin 3) (ne : i ≠ j) :
    dist (vertex 3 i.val) (vertex 3 j.val)^2 = 3 := by
  rw [dist_sq]
  dsimp [vertex]
  let a := 2*π*i.val/3
  let b := 2*π*j.val/3
  have dot : Real.cos (a-b) = -1/2 := by
    have eq : a-b=2*π*((i.val:ℝ)-j.val)/3 := by dsimp [a,b]; ring
    rw [eq]
    have diff : (i.val:ℝ)-j.val=1 ∨ (i.val:ℝ)-j.val=2 ∨
        (i.val:ℝ)-j.val= -1 ∨ (i.val:ℝ)-j.val= -2 := by
      have d : i.val ≠ j.val := fun e => ne (Fin.ext e)
      have choices : i.val=j.val+1 ∨ i.val=j.val+2 ∨ j.val=i.val+1 ∨ j.val=i.val+2 := by omega
      rcases choices with h|h|h|h <;> rw [h] <;> push_cast <;> grind
    rcases diff with d|d|d|d <;> rw [d]
    · rw [show 2*π*1/3=π-π/3 by ring,Real.cos_pi_sub,Real.cos_pi_div_three]; ring
    · rw [show 2*π*2/3=π/3+π by ring,Real.cos_add_pi,Real.cos_pi_div_three]; ring
    · rw [show 2*π*(-1)/3= -(π-π/3) by ring,Real.cos_neg,Real.cos_pi_sub,Real.cos_pi_div_three]; ring
    · rw [show 2*π*(-2)/3= -(π/3+π) by ring,Real.cos_neg,Real.cos_add_pi,Real.cos_pi_div_three]; ring
  rw [Real.cos_sub] at dot
  change (Real.cos a-Real.cos b)^2+(Real.sin a-Real.sin b)^2=3
  linarith only [dot,Real.cos_sq_add_sin_sq a,Real.cos_sq_add_sin_sq b]

/-- Every pair of triangle vertices is farther apart than the diagonal
of the positive square of the same area, even when flips are allowed. -/
theorem noPairTriangle {s : ℝ} (hs : 0<s)
    (eq : volume (regularPolygon 3) = volume (square s))
    (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon 3) (hB : (⋃ i,g i '' C i) = square s) : False := by
  rw [volumeSquare,←ENNReal.ofReal_pow hs.le] at eq
  have bound : s^2 < 1.5 := by
    apply (ENNReal.ofReal_lt_ofReal_iff (by norm_num : (0:ℝ)<1.5)).mp
    rw [←eq]; exact triangleArea
  have hit (i : Fin 3) : ∃ j, g j (vertex 3 i.val) ∈ square s := by
    have hi : vertex 3 i.val ∈ regularPolygon 3 := subset_convexHull ℝ _ ⟨i,rfl⟩
    rw [←hA] at hi
    obtain ⟨j,hj⟩ := mem_iUnion.mp hi
    exact ⟨j,by rw [←hB]; exact mem_iUnion.mpr ⟨j,_,hj,rfl⟩⟩
  choose f hf using hit
  have inj : Function.Injective f := by
    intro i j e
    by_contra ne
    have tri := triangleSeparated i j ne
    have p := hf i
    rw [e] at p
    have q := hf j
    rw [←(g (f j)).dist_eq,dist_sq] at tri
    obtain ⟨x0,xs,y0,ys⟩ := p
    obtain ⟨z0,zs,w0,ws⟩ := q
    have coord {u v : ℝ} (l : 0 ≤ u) (r : u ≤ s) (a : 0 ≤ v) (b : v ≤ s) :
        (u-v)^2 ≤ s^2 := by apply sq_le_sq' <;> linarith
    linarith only [tri,bound,coord x0 xs z0 zs,coord y0 ys w0 ws]
  have low := Fintype.card_le_of_injective f inj
  norm_num at low

end

/-- One source point is missed, one target point is missed, or two
target points in the interior demand the same source point. -/
def obstruction (n : ℕ) (s : ℝ) (g : Fin 2 → P ≃ᵢ P) :=
    (∃ x ∈ regularPolygon n, ∀ j, g j x ∉ square s) ∨
    (∃ y ∈ square s, ∀ j, (g j).symm y ∉ regularPolygon n) ∨
    ∃ x, collision s g x

theorem twoWitness {n : ℕ} (hn : n=3 ∨ 5 ≤ n) {s : ℝ} (hs : 0<s)
    (area : MeasureTheory.volume (regularPolygon n) = MeasureTheory.volume (square s))
    (g : Fin 2 → P ≃ᵢ P) : obstruction n s g := by
  by_contra fail
  have none : ¬∃ x, collision s g x := fun e => fail (.inr (.inr e))
  let C := fun j => regularPolygon n ∩ (g j ⁻¹' square s)
  have old : (⋃ i,C i) = regularPolygon n := by
    refine Set.Subset.antisymm (iUnion_subset (fun _ _ h => h.1)) ?_
    intro x hx
    by_contra miss
    exact fail (.inl ⟨x,hx,fun j ex => miss (mem_iUnion.mpr ⟨j,hx,ex⟩)⟩)
  have new : (⋃ i,g i '' C i) = square s := by
    apply Set.Subset.antisymm
    · apply iUnion_subset
      rintro j _ ⟨x,hx,rfl⟩
      exact hx.2
    · intro y hy
      by_contra miss
      apply fail
      refine .inr (.inl ⟨y,hy,?_⟩)
      intro j ex
      apply miss
      refine mem_iUnion.mpr ⟨j,(g j).symm y,⟨ex,?_⟩,(g j).apply_symm_apply y⟩
      change g j ((g j).symm y) ∈ square s
      simpa using hy
  let : NeZero n := ⟨by omega⟩
  rcases hn with rfl|ge
  · exact noPairTriangle hs area g C old new
  have hex : n=6 → s^2<3 := by
    intro e; subst n; exact squareAreaHex hs area
  exact noPairCover ge hs (areaLower ge hs area) hex g C old new none

#print axioms twoWitness

end OMA.TwoWitness
