import OMAStatements.S_oeis_a110312

/-
Two isometries cannot turn a regular polygon with n ≥ 5 into a rectangle.
Kish (https://hexagonmath.org/2611.01467v1) reports the exclusion for
polygonal cuts. This proof uses a separate approach via disk covers,
vertex counts and the relative action of the two isometries.

The main theorem noTwoMotions allows arbitrary subsets, including
nonmeasurable ones. Before and after moving the pieces, their respective
overlaps can independently be null sets or sets of first category.
No area assumption is made. The corollary noTwoClosed applies to closed
pieces with disjoint interiors in both configurations, even with curves,
infinitely many components, or boundaries of positive area. The corollary
noTwoPartitions applies to arbitrary pointwise disjoint partitions.

For any finite family of pieces, distinctMotions proves that at least
three distinct isometries must be used under the uniform overlap
hypotheses SmallOverlaps, independently in each arrangement.
The theorem atLeastThree specializes this to OMA polygonal pieces.

The auxiliary theorem twoArea works for arbitrary closed finite-area
figures in the plane with null frontiers. It derives area equality by
telescoping along the relative isometry, without integrating indicators
of the individual pieces.
-/

namespace OMA.Rectangle
open OMA.S_oeis_a110312 Set Real Filter Topology MeasureTheory
open scoped ENNReal Classical
noncomputable section
variable {n : ℕ} [NeZero n]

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

theorem regMem (i : ZMod n) : vertex n i.val ∈ regularPolygon n :=
  subset_convexHull ℝ _ ⟨⟨i.val,ZMod.val_lt i⟩,rfl⟩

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

theorem dualLocal (c s A B : ℝ) (trig : c^2+s^2=1) (hi : c<1)
    (l : c*A+s*B ≤ A) (r : c*A-s*B ≤ A) : 0 ≤ A ∧ (1+c)*B^2 ≤ (1-c)*A^2 := by
  constructor
  · by_contra! h
    nlinarith only [l,r,mul_neg_of_pos_of_neg (sub_pos.mpr hi) h]
  · have zz := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr r)
    have hsq : (1-c)*((1+c)*B^2-(1-c)*A^2) ≤ 0 := by
      linarith only [zz,congrArg (fun z : ℝ => z*B^2) trig]
    have w : (1+c)*B^2-(1-c)*A^2 ≤ 0 :=
      nonpos_of_mul_nonpos_right hsq (sub_pos.mpr hi)
    exact sub_nonpos.mp w

theorem inDiskSupport (hn : 5 ≤ n) {R : ℝ} (hR : 2*R^2 ≤ 1+Real.cos (2*π/n)) (f : StrongDual ℝ P) (x : P)
    (hx : dist x 0 ≤ R) : ∃ i : ZMod n, f x ≤ f (vertex n i.val) := by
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
  obtain ⟨nonneg,co⟩ := dualLocal c s A B trig hi l r
  have unit : (v 0)^2+(v 1)^2=1 := by
    have u := dist_sq v 0
    have d : dist v 0=1 := vertex_dist _ _
    simp [d] at u; linarith
  have mag : a^2+b^2=A^2+B^2 := by
    dsimp [A,B]; linear_combination -(a^2+b^2)*unit
  have d2 : x 0 ^2 + x 1 ^2 ≤ R^2 := by
    have u := pow_le_pow_left₀ dist_nonneg hx 2
    rw [dist_sq] at u; simpa using u
  have cross := mul_le_mul_of_nonneg_left d2 (add_nonneg (sq_nonneg a) (sq_nonneg b))
  have pos : (a*x 0+b*x 1)^2 ≤ A^2 := by
    have bound : 2*R^2 ≤ 1+c := hR
    have cap : (a^2+b^2)*R^2 ≤ A^2 := by
      rw [mag]
      linarith only [co,mul_le_mul_of_nonneg_right bound (add_nonneg (sq_nonneg A) (sq_nonneg B))]
    linarith only [cross,cap,sq_nonneg (a*x 1-b*x 0)]
  rw [eval,eval]
  change a*x 0+b*x 1 ≤ A
  nlinarith only [pos,nonneg]

theorem innerDisk (hn : 5 ≤ n) {R : ℝ} (hR : 2*R^2 ≤ 1+Real.cos (2*π/n)) :
    Metric.closedBall (0:P) R ⊆ regularPolygon n := by
  intro x hx
  by_contra h
  obtain ⟨f,t,below,above⟩ := geometric_hahn_banach_closed_point
    (show Convex ℝ (regularPolygon n) from convex_convexHull _ _) (poly_closed n) h
  obtain ⟨i,hi⟩ := inDiskSupport (n:=n) hn hR f x hx
  exact not_lt_of_ge hi ((below _ (regMem i)).trans above)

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

theorem minChord (_hn : 5 ≤ n) (i j : ZMod n) (ne : j ≠ i) :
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

theorem sideCap (hn : 5 ≤ n) (A : Finset (ZMod n)) (X Y : ZMod n → ℝ)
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

def box (s : Fin 2 → ℝ) : Set P := {p | 0 ≤ p 0 ∧ p 0 ≤ s 0 ∧ 0 ≤ p 1 ∧ p 1 ≤ s 1}

theorem boxClosed (s : Fin 2 → ℝ) : IsClosed (box s) := by
  have h (i : Fin 2) : Continuous (fun p:P => p i) := by fun_prop
  exact (isClosed_le continuous_const (h 0)).inter ((isClosed_le (h 0) continuous_const).inter
    ((isClosed_le continuous_const (h 1)).inter (isClosed_le (h 1) continuous_const)))

omit [NeZero n] in
/-- At a vertex not reached by the second motion, every direction into
the polygon must initially enter the rectangle under the first motion. -/
theorem boxDirection {s : Fin 2 → ℝ} (g h : P ≃ᵢ P)
    (cover : ∀ z ∈ regularPolygon n, g z ∈ box s ∨ h z ∈ box s)
    (v : P) (hv : v ∈ regularPolygon n) (miss : h v ∉ box s)
    (z : P) (hz : z ∈ regularPolygon n) (a : Fin 2) :
    (g v a = 0 → 0 ≤ g z a) ∧ (g v a = s a → g z a ≤ s a) := by
  let p (t : ℝ) := (1-t) • v + t • z
  have cont : Continuous (fun t => h (p t)) := h.continuous.comp (by unfold p; fun_prop)
  have m : h (p 0) ∈ (box s)ᶜ := by simpa [p] using miss
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), h (p t) ∈ (box s)ᶜ :=
    (cont.continuousWithinAt).eventually ((boxClosed s).isOpen_compl.mem_nhds m)
  have lo : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have up : ∀ᶠ t in 𝓝[>] (0:ℝ), t<1 := (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,mt,lt,ut⟩ := (ev.and (lo.and up)).exists
  have mem : p t ∈ regularPolygon n :=
    convex_convexHull ℝ _ hv hz (sub_nonneg.mpr ut.le) lt.le (by ring)
  have sq := (cover _ mem).resolve_right mt
  have coord : 0 ≤ g (p t) a ∧ g (p t) a ≤ s a := by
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
  change 0 ≤ (1-t) * g v a + t * g z a ∧ (1-t) * g v a + t * g z a ≤ s a at coord
  constructor
  · intro e; rw [e] at coord; by_contra! bad
    nlinarith only [coord.1,mul_neg_of_pos_of_neg lt bad]
  · intro e; rw [e] at coord; by_contra! bad
    nlinarith only [coord.2,mul_pos lt (sub_pos.mpr bad)]

theorem boxDouble (hn : 5 ≤ n) {s : Fin 2 → ℝ} (g h : P ≃ᵢ P)
    (cover : ∀ z ∈ regularPolygon n, g z ∈ box s ∨ h z ∈ box s)
    (i : ZMod n) (corner : ∀ a : Fin 2, g (vertex n i.val) a = 0 ∨ g (vertex n i.val) a = s a) :
    h (vertex n i.val) ∈ box s := by
  by_contra miss
  obtain ⟨j,k,distances⟩ := regObtuse hn i
  have dir (r : ZMod n) (a : Fin 2) := boxDirection g h cover _ (regMem i) miss _ (regMem r) a
  have pos (a : Fin 2) : 0 ≤ (g (vertex n j.val) a-g (vertex n i.val) a)*(g (vertex n k.val) a-g (vertex n i.val) a) := by
    rcases corner a with l|r
    · rw [l,sub_zero,sub_zero]
      exact mul_nonneg ((dir j a).1 l) ((dir k a).1 l)
    · rw [r]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ((dir j a).2 r)) (sub_nonpos.mpr ((dir k a).2 r))
  rw [←g.dist_eq (vertex n j.val) (vertex n i.val),←g.dist_eq (vertex n k.val) (vertex n i.val),
    ←g.dist_eq (vertex n j.val) (vertex n k.val),dist_sq,dist_sq,dist_sq] at distances
  linarith only [pos 0,pos 1,distances]

theorem boxFar {s : Fin 2 → ℝ} (hs : ∀ a, 0<s a) (big : 4<(s 0)^2+(s 1)^2) (p x y : P)
    (cov : ∀ q ∈ box s, dist q x ≤ 1 ∨ dist q y ≤ 1)
    (corner : ∀ a : Fin 2, p a=0 ∨ p a=s a) (near : dist p x=1) :
    1 < dist p y := by
  let q : P := !₂[s 0-p 0,s 1-p 1]
  have comp (a : Fin 2) : 0 ≤ s a-p a ∧ s a-p a ≤ s a := by
    rcases corner a with l|l <;> rw [l] <;> constructor <;> linarith [hs a]
  have inq : q ∈ box s := ⟨(comp 0).1,(comp 0).2,comp 1⟩
  have far : 4 < dist p q ^ 2 := by
    rw [dist_sq]
    change 4 < (p 0-(s 0-p 0))^2 + (p 1-(s 1-p 1))^2
    rcases corner 0 with l|l <;> rcases corner 1 with r|r <;> rw [l,r] <;> nlinarith
  by_contra! h
  have small : dist p q ≤ 2 := by
    rcases cov _ inq with left|right
    · linarith only [near,left,dist_triangle_right p q x]
    · linarith only [h,right,dist_triangle_right p q y]
  nlinarith only [small,far,dist_nonneg (x:=p) (y:=q)]

/-- A corner is marked when the ray toward the centre enters the open
rectangle. The centre itself can be outside the rectangle. -/
def inward (s : Fin 2 → ℝ) (p c : P) :=
    ∀ a : Fin 2, (p a = 0 ∧ 0 < c a) ∨ (p a = s a ∧ c a < s a)

theorem atCorner {s : Fin 2 → ℝ} {p c : P} (flag : inward s p c) :
    ∀ a, p a=0 ∨ p a=s a := fun a => (flag a).imp And.left And.left

theorem boxOpen {s : Fin 2 → ℝ} (hs : ∀ a, 0<s a) (g : P ≃ᵢ P) (v : P)
    (flag : inward s (g v) (g 0)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), g ((1-t) • v + t • (0:P)) ∈ interior (box s) := by
  let p (t : ℝ) := g ((1-t) • v + t • (0:P))
  have eq (t : ℝ) : p t = (1-t) • g v + t • g 0 := by
    let f := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    have ee := f.apply_lineMap v 0 t
    rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module] at ee
    exact ee
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have strict (a : Fin 2) : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < p t a ∧ p t a < s a := by
    have cont : Continuous (fun t => p t a) := by unfold p; fun_prop
    rcases flag a with ⟨l,r⟩|⟨l,r⟩
    · have h : p 0 a < s a := by simpa [p,l] using hs a
      have up : ∀ᶠ t in 𝓝[>] (0:ℝ), p t a < s a :=
        cont.continuousWithinAt.eventually (gt_mem_nhds h)
      filter_upwards [pos,up] with t t0 ht
      refine ⟨?_,ht⟩
      rw [eq]; change 0 < (1-t)*g v a+t*g 0 a
      rw [l,mul_zero,zero_add]; exact mul_pos t0 r
    · have h : 0 < p 0 a := by simpa [p,l] using hs a
      have lo : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < p t a :=
        cont.continuousWithinAt.eventually (lt_mem_nhds h)
      filter_upwards [pos,lo] with t t0 ht
      refine ⟨ht,?_⟩
      rw [eq]; change (1-t)*g v a+t*g 0 a < s a
      rw [l]; nlinarith only [mul_pos t0 (sub_pos.mpr r)]
  filter_upwards [strict 0,strict 1] with t e0 e1
  have c (a : Fin 2) : Continuous (fun z : P => z a) := by fun_prop
  apply mem_interior_iff_mem_nhds.mpr
  have evo (a : Fin 2) (ha : 0 < p t a ∧ p t a < s a) :
      ∀ᶠ z : P in 𝓝 (p t), 0 < z a ∧ z a < s a :=
    ((c a).tendsto _).eventually (Ioo_mem_nhds ha.1 ha.2)
  exact ((evo 0 e0).and (evo 1 e1)).mono fun _ hz => ⟨hz.1.1.le,hz.1.2.le,hz.2.1.le,hz.2.2.le⟩

omit [NeZero n] in
/-- Two distinct pieces cannot both be forced to occupy the same open set. -/
theorem boxNotBoth {s : Fin 2 → ℝ} (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon n) (hB : (⋃ i,g i '' C i) = box s)
    (disj : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j)))
    (v : P) (hs : ∀ a, 0 < s a) (flag : ∀ j, inward s (g j v) (g j 0))
    (far : ∀ j k, j ≠ k → 1 < dist (g j v) (g k 0)) : False := by
  let z (t : ℝ) := (1-t) • v + t • (0:P)
  have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩; exact (vertex_dist n j).le
  have ev (j k : Fin 2) (ne : j ≠ k) : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < dist (g j (z t)) (g k 0) := by
    have cont : Continuous (fun t => dist (g j (z t)) (g k 0)) := by
      unfold z; fun_prop
    have w : 1 < dist (g j (z 0)) (g k 0) := by simpa [z] using far j k ne
    exact (cont.continuousWithinAt).eventually (lt_mem_nhds w)
  have openAll : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ j, g j (z t) ∈ interior (box s) :=
    Filter.eventually_all.mpr (fun j => boxOpen hs (g j) v (flag j))
  obtain ⟨t,here,f,r⟩ := (openAll.and ((ev 0 1 (by decide)).and (ev 1 0 (by decide)))).exists
  have piece (j k : Fin 2) (ne : j ≠ k) (away : 1 < dist (g j (z t)) (g k 0)) :
      z t ∈ interior (C j) := by
    have op : g j (z t) ∈ interior (box s) := here j
    have good : ∀ᶠ y in 𝓝 (z t), g j y ∈ box s :=
      ((g j).continuous.tendsto _).eventually (mem_interior_iff_mem_nhds.mp op)
    have cont : Continuous (fun y => dist (g j y) (g k 0)) := (g j).continuous.dist continuous_const
    have miss : ∀ᶠ y in 𝓝 (z t), 1 < dist (g j y) (g k 0) :=
      (cont.tendsto _).eventually (lt_mem_nhds away)
    apply mem_interior_iff_mem_nhds.mpr
    apply (good.and miss).mono
    rintro y ⟨mem,gt⟩
    rw [←hB] at mem
    obtain ⟨b,w,hw,e⟩ := mem_iUnion.mp mem
    rcases (show b=j ∨ b=k by omega) with rfl|rfl
    · exact (g b).injective e ▸ hw
    · rw [←e,(g b).dist_eq] at gt
      have le : dist w (0:P) ≤ 1 := disk (by rw [←hA]; exact mem_iUnion.mpr ⟨b,hw⟩)
      exact False.elim (not_lt_of_ge le gt)
  exact Set.disjoint_left.mp (disj (by decide : (0:Fin 2)≠1))
    (piece 0 1 (by decide) f) (piece 1 0 (by decide) r)

omit [NeZero n] in
/-- A rectangle corner approached along an edge cannot be the unique
extreme point of the covering polygon in the normal direction of that
edge. The other disk cannot reach any sufficiently close point. -/
theorem blocked {s : Fin 2 → ℝ} (hs : ∀ a, 0<s a) (big : 4 < (s 0)^2+(s 1)^2)
    (g : Fin 2 → P ≃ᵢ P)
    (cov : ∀ p ∈ box s, ∃ i : Fin 2, dist p (g i 0) ≤ 1 ∧ p ∈ g i '' regularPolygon n)
    (j : Fin 2) (p r : P) (a b : Fin 2)
    (hp : p ∈ g j '' regularPolygon n) (cp : ∀ t, p t=0 ∨ p t=s t)
    (cr : ∀ t, r t=0 ∨ r t=s t)
    (same : p a=r a) (ne : p b ≠ r b) (i : ZMod n) (u : ℝ)
    (maxi : ∀ k : ZMod n, k ≠ i → u * g j (vertex n k.val) a < u * g j (vertex n i.val) a)
    (lower : u * g j (vertex n i.val) a ≤ u * p a) : False := by
  have eq := regExtreme (g j) i p hp a u maxi lower
  have near : dist p (g j 0)=1 := by rw [←eq,(g j).dist_eq]; exact vertex_dist _ _
  let z (t : ℝ) := (1-t) • p + t • r
  have ev (k : Fin 2) : ∀ᶠ t in 𝓝[>] (0:ℝ), k ≠ j → 1 < dist (z t) (g k 0) := by
    by_cases h : k=j
    · exact Filter.Eventually.of_forall (fun t bad => (bad h).elim)
    have far : 1 < dist p (g k 0) := by
      apply boxFar hs big _ _ _ _ cp near
      intro q hq; obtain ⟨l,hl,_⟩ := cov q hq
      rcases (show l=j ∨ l=k by omega) with rfl|rfl
      · exact .inl hl
      · exact .inr hl
    have d : 1 < dist (z 0) (g k 0) := by simpa [z] using far
    have cont : Continuous (fun t => dist (z t) (g k 0)) := by unfold z; fun_prop
    have e : ∀ᶠ t in 𝓝[>] (0:ℝ), 1 < dist (z t) (g k 0) :=
      cont.continuousWithinAt.eventually (lt_mem_nhds d)
    exact e.mono (fun _ f _ => f)
  have miss : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k, k ≠ j → 1 < dist (z t) (g k 0) :=
    Filter.eventually_all.mpr ev
  have lo : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have up : ∀ᶠ t in 𝓝[>] (0:ℝ), t<1 := (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,mt,lt,ut⟩ := (miss.and (lo.and up)).exists
  have inside (c : Fin 2) : 0 ≤ z t c ∧ z t c ≤ s c := by
    change 0 ≤ (1-t)*p c + t*r c ∧ (1-t)*p c + t*r c ≤ s c
    rcases cp c with l|l <;> rcases cr c with k|k <;> rw [l,k] <;> constructor <;>
      nlinarith only [hs c,mul_pos lt (hs c),mul_pos (sub_pos.mpr ut) (hs c)]
  obtain ⟨k,hk,hz⟩ := cov (z t) ⟨(inside 0).1,(inside 0).2,inside 1⟩
  have hkj : k = j := by by_contra f; exact not_lt_of_ge hk (mt k f)
  rw [hkj] at hz
  have za : z t a = p a := by
    change (1-t)*p a + t*r a = p a
    rw [same]; ring
  have again := regExtreme (g j) i (z t) hz a u maxi (by rw [za]; exact lower)
  have zsame := congrArg (fun x : P => x b) (again.symm.trans eq)
  change (1-t)*p b + t*r b = p b at zsame
  apply ne
  exact mul_left_cancel₀ lt.ne' (show t*p b=t*r b by linarith only [zsame])

theorem areaSmall (hn : 5 ≤ n) {s : Fin 2 → ℝ} (hs : ∀ a, 0<s a)
    (area : volume (regularPolygon n) ≤ volume (box s)) : 2 < s 0*s 1 := by
  have bound : volume (Metric.closedBall (0:P) 0.805) ≤ volume (box s) := by
    apply (measure_mono (innerDisk (n:=n) (by omega) (R:=0.805) ?_)).trans area
    let t := 2*π/n
    let c := Real.cos t
    have bound : t ≤ 2*π/5 := by
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hn)
    have lo : 0.30 ≤ c := by
      have bnd : 0.30 ≤ Real.cos (2*π/5) := by
        rw [show 2*π/5=2*(π/5) by ring,Real.cos_two_mul,Real.cos_pi_div_five]
        nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg (5:ℝ),
          show 2.23 ≤ Real.sqrt 5 by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg (5:ℝ)]]
      exact bnd.trans (Real.cos_le_cos_of_nonneg_of_le_pi (by unfold t; positivity)
        (by linarith [Real.pi_pos]) bound)
    change _ ≤ 1+c
    linarith only [lo]
  unfold box at bound
  rw [volumeRect,sub_zero,sub_zero,←ENNReal.ofReal_mul (hs 0).le,
    EuclideanSpace.volume_closedBall_fin_two,←ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 0.805),
    ←ENNReal.ofReal_mul (by positivity)] at bound
  have real := (ENNReal.ofReal_le_ofReal_iff (mul_pos (hs 0) (hs 1)).le).mp bound
  linarith [Real.pi_gt_d2]

/-- If half the vertices satisfy the test, the rectangle's width and
the disk centre are fixed. A vertical polygon edge joins opposite classes. -/
def Flat (A : Finset (ZMod n)) (X Y : ZMod n → ℝ) (s a b c t : ℝ) : Prop :=
  2*A.card = n ∧ s = 2*c ∧ a=c ∧ -t ≤ b ∧ b ≤ t ∧
  (∀ i, i ∈ A → b+t ≤ Y i) ∧ (∀ i, i ∉ A → Y i ≤ b-t) ∧
  (∃ i ∈ A, ∃ j ∉ A, X i = X j ∧ Y i=b+t ∧ Y j=b-t)

theorem halfSpace (even : n%2=0) (A : Finset (ZMod n)) (X Y : ZMod n → ℝ)
    (a b : ℝ) (radius : ∀ i, (X i-a)^2+(Y i-b)^2=1)
    (metric : ∀ i j, dist (vertex n i.val) (vertex n j.val)^2=(X i-X j)^2+(Y i-Y j)^2)
    (pos : ∀ i ∈ A, b < Y i) : 2*A.card ≤ n := by
  by_contra! h
  obtain ⟨i,hi,d,lo,up,hj⟩ := cyclicGap A (n/2) (by omega) (by omega)
  have e := cyclicChord i d (by omega)
  have eq : 2*π*d/n=π := by
    have d2 : 2*(d:ℝ)=n := by exact_mod_cast (show 2*d=n by omega)
    rw [div_eq_iff (by exact_mod_cast NeZero.ne n : (n:ℝ) ≠ 0)]
    linear_combination π*d2
  rw [eq,Real.cos_pi,metric] at e
  let j := i+(d:ZMod n)
  have sy := add_pos (sub_pos.mpr (pos i hi)) (sub_pos.mpr (pos j hj))
  nlinarith only [radius i,radius j,e,sq_pos_of_pos sy,sq_nonneg (X i-a+(X j-a))]

/-- If one motion counts at least half the vertices, the side has
exactly twice the apothem as width and the polygon has even order. -/
theorem edgeFlat (hn : 5 ≤ n) (A : Finset (ZMod n))
    (X Y : ZMod n → ℝ) (s a b : ℝ) (hs : 0<s) (c t : ℝ) (hc : 0<c) (ht : 0<t)
    (circle : c^2+t^2=1) (chord : (2*c)^2=2+2*Real.cos (2*π/n))
    (bounds : (∃ i, X i ≤ 0) ∧ (∃ i, s ≤ X i))
    (inside : ∀ i ∈ A, 0 ≤ X i ∧ X i ≤ s ∧ 0 ≤ Y i)
    (radius : ∀ i, (X i-a)^2+(Y i-b)^2=1)
    (metric : ∀ i j, dist (vertex n i.val) (vertex n j.val)^2=(X i-X j)^2+(Y i-Y j)^2)
    (left : (0-a)^2+b^2 ≤ 1) (right : (s-a)^2+b^2 ≤ 1)
    (exclude : ∀ i ∈ A, ((X i=0 ∧ 0<a) ∨ (X i=s ∧ a<s)) → Y i=0 → 0<b → False)
    (noExtreme : ∀ i ∈ A, (∀ k, k ≠ i → X k < X i) ∨ (∀ k, k ≠ i → X i < X k) → False)
    (many : n≤2*A.card) : Flat A X Y s a b c t := by
  have upper (i : ZMod n) (hi : i ∈ A) : b ≤ Y i := by
    by_contra! lower
    obtain ⟨l,r,y⟩ := inside i hi
    have cp := lowerContact l r y left right (radius i) lower
    apply exclude i hi _ cp.2 (lt_of_le_of_lt y lower)
    have hit := radius i
    rw [cp.2] at hit
    rcases cp.1 with h|h
    · refine .inl ⟨h,?_⟩; rw [h] at hit
      by_contra! neg
      nlinarith only [hit,right,mul_nonpos_of_nonneg_of_nonpos hs.le neg,sq_pos_of_pos hs]
    · refine .inr ⟨h,?_⟩; rw [h] at hit
      by_contra! ge
      nlinarith only [hit,left,mul_le_mul_of_nonneg_left ge hs.le,sq_pos_of_pos hs]
  have width := sideCap hn A X Y s a b
    (fun i hi => ⟨(inside i hi).1,(inside i hi).2.1⟩) radius metric noExtreme (2*c) (by positivity) chord
  have order (u : ZMod n) (hu : u ∈ A) (v : ZMod n) (hv : v ∈ A) (le : X v ≤ X u)
      (far : (2*c)^2 ≤ dist (vertex n u.val) (vertex n v.val)^2) :
      X u=a+c ∧ X v=a-c := by
    have bd := arcWidth (radius u) (radius v)
      (sub_nonneg.mpr (upper u hu)) (sub_nonneg.mpr (upper v hv))
      (sub_le_sub_right le a) (width v hv).1 (width u hu).2 le_rfl (by positivity)
    rw [metric] at far
    have gap : 2*c ≤ X u-X v := by
      by_contra! bad
      nlinarith only [bd,far,mul_pos hc (sub_pos.mpr bad)]
    constructor <;> linarith only [gap,width u hu,width v hv]
  obtain ⟨i,hi,d,lo,up,hj⟩ := cyclicGap A ((n-1)/2) (by omega) (by omega)
  have far : 2+2*Real.cos (2*π/n) ≤ dist (vertex n (i+(d:ZMod n)).val) (vertex n i.val)^2 := by
    have pn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
    have gap := cyclicChord i d (by omega)
    rw [gap]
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
  let j := i+(d:ZMod n)
  have even : n%2=0 := by
    by_contra neg
    have odd : n%2=1 := by omega
    have far' : 2+2*Real.cos (2*π/n) < dist (vertex n j.val) (vertex n i.val)^2 := by
      unfold j; rw [cyclicChord i d (by omega)]
      have pn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
      have l : (n:ℝ) < 2*d+2 := by exact_mod_cast (show n < 2*d+2 by omega)
      have k : 2*(d:ℝ) < n+2 := by exact_mod_cast (show 2*d < n+2 by omega)
      let t := 2*π*d/n
      have b : |t-π| < 2*π/n := by
        rw [abs_lt]
        constructor <;> unfold t <;> field_simp <;> linarith only [l,k]
      have u : 2*π/n ≤ π := by
        have q : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
        apply (div_le_iff₀ pn).mpr; linarith only [mul_le_mul_of_nonneg_left q Real.pi_pos.le]
      have hh := Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) u b
      rw [Real.cos_abs,Real.cos_sub_pi] at hh
      unfold t at hh; linarith only [hh]
    have close (u : ZMod n) (hu : u ∈ A) (v : ZMod n) (hv : v ∈ A) (le : X v ≤ X u) :
        dist (vertex n u.val) (vertex n v.val)^2 ≤ (2*c)^2 := by
      have bd := arcWidth (radius u) (radius v)
        (sub_nonneg.mpr (upper u hu)) (sub_nonneg.mpr (upper v hv))
        (sub_le_sub_right le a) (width v hv).1 (width u hu).2
        (show X u-a-(X v-a) ≤ 2*c by linarith only [(width v hv).1,(width u hu).2]) (by positivity)
      rw [metric]; linarith only [bd]
    rw [←chord] at far'
    rcases le_total (X j) (X i) with h|h
    · rw [dist_comm] at far'; exact not_lt_of_ge (close _ hi _ hj h) far'
    · exact not_lt_of_ge (close _ hj _ hi h) far'
  have metricFar : (2*c)^2 ≤ dist (vertex n j.val) (vertex n i.val)^2 := by rw [chord]; exact far
  have endpoints : ∃ u ∈ A, ∃ v ∈ A, X u=a+c ∧ X v=a-c := by
    rcases le_total (X j) (X i) with h|h
    · exact ⟨i,hi,j,hj,order _ hi _ hj h (by rw [dist_comm]; exact metricFar)⟩
    · exact ⟨j,hj,i,hi,order _ hj _ hi h metricFar⟩
  obtain ⟨u,hu,v,hv,xu,xv⟩ := endpoints
  have close (k l : ZMod n) (ne : k ≠ l) : (X k-a+(X l-a))^2 ≤ (2*c)^2 := by
    have mn := minChord hn k l ne.symm
    rw [metric] at mn
    linarith only [radius k,radius l,chord,mn,sq_nonneg (Y k-b+(Y l-b))]
  have rangeX (k : ZMod n) : a-c ≤ X k ∧ X k ≤ a+c := by
    constructor
    · by_contra! h
      have ne : k ≠ v := by intro e; rw [e,xv] at h; exact lt_irrefl _ h
      have bound := close k v ne; rw [xv] at bound
      nlinarith only [h,hc,bound]
    · by_contra! h
      have ne : k ≠ u := by intro e; rw [e,xu] at h; exact lt_irrefl _ h
      have bound := close k u ne; rw [xu] at bound
      nlinarith only [h,hc,bound]
  have rangeY (k : ZMod n) : b+t ≤ Y k ∨ Y k ≤ b-t := by
    have xs : (X k-a)^2 ≤ c^2 := by apply sq_le_sq' <;> linarith only [rangeX k]
    by_contra! h
    nlinarith only [xs,circle,radius k,mul_pos (sub_pos.mpr h.1) (sub_pos.mpr h.2)]
  have upY (k : ZMod n) (hk : k ∈ A) : b+t ≤ Y k :=
    (rangeY k).resolve_right (by linarith only [upper k hk,ht])
  have num := halfSpace even A X Y a b radius metric (fun k h => by linarith only [upY k h,ht])
  have lowY (k : ZMod n) (hk : k ∉ A) : Y k ≤ b-t := by
    apply (rangeY k).resolve_left
    intro high
    have add := halfSpace even (insert k A) X Y a b radius metric (by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|e
      · linarith only [high,ht]
      · linarith only [upY z e,ht])
    rw [Finset.card_insert_of_notMem hk] at add; omega
  obtain ⟨⟨k,hk⟩,⟨l,hl⟩⟩ := bounds
  have center : a=c := by linarith only [xv,(inside v hv).1,hk,(rangeX k).1]
  have wide : s=2*c := by linarith only [center,xu,(inside u hu).2.1,hl,(rangeX l).2]
  have bnd : b^2 ≤ t^2 := by rw [center] at left; linarith only [circle,left]
  have ytop : Y u=b+t := by
    have rad := radius u; rw [xu] at rad
    nlinarith only [rad,circle,upY u hu,ht]
  have other : ∃ w, w ≠ u ∧ X u ≤ X w := by
    by_contra! neg
    exact noExtreme u hu (.inl neg)
  obtain ⟨w,wu,wx⟩ := other
  have xw : X u=X w := le_antisymm wx (by linarith only [xu,(rangeX w).2])
  have yw : Y w=b-t := by
    have diff := minChord hn u w wu
    rw [metric,xw,ytop] at diff
    have rad := radius w; rw [←xw,xu] at rad
    nlinarith only [rad,circle,diff,chord,ht,sq_nonneg (Y w-b+t),sq_pos_of_pos ht]
  exact ⟨by omega,wide,center,by nlinarith only [bnd,ht],by nlinarith only [bnd,ht],upY,lowY,
    u,hu,w,fun hw => by linarith only [yw,upY w hw,ht],xw,ytop,yw⟩

theorem existsExtreme (g : P ≃ᵢ P) (p : P)
    (hp : p ∈ g '' regularPolygon n) (u : ℝ) :
    ∃ i : ZMod n, u*p 0 ≤ u*g (vertex n i.val) 0 := by
  by_contra! h
  let T := {z : P | u*z 0 < u*p 0}
  have conv : Convex ℝ T := by
    intro x hx y hy a b ha hb eq
    change u*x 0 < u*p 0 at hx
    change u*y 0 < u*p 0 at hy
    change u*(a*x 0+b*y 0) < u*p 0
    rcases eq_or_lt_of_le ha with e|e
    · rw [←e,show b=1 by linarith]; linarith only [hy]
    · linarith only [mul_lt_mul_of_pos_left hx e,mul_le_mul_of_nonneg_left hy.le hb,
        congrArg (fun r : ℝ => r*(u*p 0)) eq]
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
    exact h k
  exact lt_irrefl _ (show u*p 0 < u*p 0 from sub hp)

def marks (n : ℕ) [NeZero n] (s : Fin 2 → ℝ) (g : P ≃ᵢ P) :=
  Finset.univ.filter (fun i : ZMod n => g (vertex n i.val) ∈ box s ∧ ¬ inward s (g (vertex n i.val)) (g 0))

theorem markCover (hm : 5 ≤ n) {s : Fin 2 → ℝ} (hs : ∀ a, 0<s a) (big : 4 < (s 0)^2+(s 1)^2)
    (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon n) (hB : (⋃ i,g i '' C i) = box s)
    (disj : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j))) :
    (Finset.univ : Finset (ZMod n)) ⊆ marks n s (g 0) ∪ marks n s (g 1) := by
  have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩; exact (vertex_dist n j).le
  have cov (p : P) (hp : p ∈ box s) : ∃ i : Fin 2, dist p (g i 0) ≤ 1 ∧ p ∈ g i '' regularPolygon n := by
    rw [← hB] at hp
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hp
    refine ⟨i,?_,z,by rw [←hA]; exact mem_iUnion.mpr ⟨i,hz⟩,rfl⟩
    rw [(g i).dist_eq]
    exact disk (by rw [← hA]; exact mem_iUnion.mpr ⟨i,hz⟩)
  have cover (z : P) (hz : z ∈ regularPolygon n) : g 0 z ∈ box s ∨ g 1 z ∈ box s := by
    rw [←hA] at hz
    obtain ⟨j,hj⟩ := mem_iUnion.mp hz
    have mem : g j z ∈ box s := by rw [←hB]; exact mem_iUnion.mpr ⟨j,z,hj,rfl⟩
    fin_cases j
    · exact .inl mem
    · exact .inr mem
  let bad (j : Fin 2) (i : ZMod n) := inward s (g j (vertex n i.val)) (g j 0)
  let A (j : Fin 2) := Finset.univ.filter (fun i : ZMod n => g j (vertex n i.val) ∈ box s ∧ ¬ bad j i)
  have both : (Finset.univ : Finset (ZMod n)) ⊆ A 0 ∪ A 1 := by
    intro i _
    by_contra h'
    have h0 : g 0 (vertex n i.val) ∈ box s → bad 0 i := by
      intro hi; by_contra e
      exact h' (Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,e⟩)))
    have h1 : g 1 (vertex n i.val) ∈ box s → bad 1 i := by
      intro hi; by_contra e
      exact h' (Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi,e⟩)))
    have mem : ∀ j, g j (vertex n i.val) ∈ box s := by
      have pair : g 0 (vertex n i.val) ∈ box s ∧ g 1 (vertex n i.val) ∈ box s := by
        rcases cover _ (regMem i) with l|r
        · exact ⟨l,boxDouble (by omega) _ _ cover i (atCorner (h0 l))⟩
        · exact ⟨boxDouble (by omega) _ _ (fun z hz => (cover z hz).symm) i (atCorner (h1 r)),r⟩
      intro j; fin_cases j
      · exact pair.1
      · exact pair.2
    have flagged (j : Fin 2) : bad j i := by
      fin_cases j
      · exact h0 (mem 0)
      · exact h1 (mem 1)
    apply boxNotBoth g C hA hB disj (vertex n i.val) hs flagged
    intro j k ne
    apply boxFar hs big _ _ _ _ (atCorner (flagged j))
    · rw [(g j).dist_eq]; exact vertex_dist _ _
    · intro q hq; obtain ⟨l,hl,_⟩ := cov q hq
      rcases (show l=j ∨ l=k by omega) with rfl|rfl
      · exact .inl hl
      · exact .inr hl
  exact both

theorem flatPose (hn : 5 ≤ n) {s : Fin 2 → ℝ} (hs : ∀ a, 0<s a)
    (diag : 4 < (s 0)^2+(s 1)^2) (c t : ℝ) (hc : 0<c) (ht : 0<t)
    (circle : c^2+t^2=1) (chord : (2*c)^2=2+2*Real.cos (2*π/n))
    (g : Fin 2 → P ≃ᵢ P)
    (cov : ∀ p ∈ box s, ∃ i : Fin 2, dist p (g i 0) ≤ 1 ∧ p ∈ g i '' regularPolygon n)
    (j : Fin 2) (top : Bool)
    (l : (!₂[0,if top then s 1 else 0] : P) ∈ g j '' regularPolygon n)
    (r : (!₂[s 0,if top then s 1 else 0] : P) ∈ g j '' regularPolygon n)
    (many : n≤2*(marks n s (g j)).card) :
    Flat (marks n s (g j)) (fun i => g j (vertex n i.val) 0)
      (fun i => if top then s 1-g j (vertex n i.val) 1 else g j (vertex n i.val) 1)
      (s 0) (g j 0 0) (if top then s 1-g j 0 1 else g j 0 1) c t := by
  let A := marks n s (g j)
  have inside (i : ZMod n) (hi : i ∈ A) := (Finset.mem_filter.mp hi).2.1
  have exclude (i : ZMod n) (hi : i ∈ A) := (Finset.mem_filter.mp hi).2.2
  have corn {x y : ℝ} (h : (!₂[x,y] : P) ∈ g j '' regularPolygon n) :
      (x-g j 0 0)^2 + (y-g j 0 1)^2 ≤ 1 := by
    have d : dist (!₂[x,y]:P) (g j 0) ≤ 1 := by
      obtain ⟨z,hz,e⟩ := h; rw [←e,(g j).dist_eq]
      have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
        apply convexHull_min _ (convex_closedBall _ _)
        rintro _ ⟨i,rfl⟩; exact (vertex_dist n i).le
      exact disk hz
    have sq := pow_le_pow_left₀ dist_nonneg d 2
    rw [dist_sq,one_pow] at sq; exact sq
  let X (i : ZMod n) := g j (vertex n i.val) 0
  let Y (i : ZMod n) := g j (vertex n i.val) 1
  have rad (i : ZMod n) : (X i-g j 0 0)^2+(Y i-g j 0 1)^2=1 := regRadius (g j) i
  have mt (i k : ZMod n) : dist (vertex n i.val) (vertex n k.val)^2=(X i-X k)^2+(Y i-Y k)^2 := by
    rw [←(g j).dist_eq (vertex n i.val) (vertex n k.val),dist_sq]

  have bounds : (∃ i, X i ≤ 0) ∧ (∃ i, s 0 ≤ X i) := by
    obtain ⟨k,hk⟩ := existsExtreme _ _ l (-1)
    obtain ⟨m,hm⟩ := existsExtreme _ _ r 1
    change -1*0 ≤ -1*X k at hk
    change 1*s 0 ≤ 1*X m at hm
    exact ⟨⟨k,by linarith only [hk]⟩,⟨m,by linarith only [hm]⟩⟩
  have corners (x y : ℝ) (lx : x=0 ∨ x=s 0) (ly : y=0 ∨ y=s 1) :
      ∀ t : Fin 2, (!₂[x,y]:P) t=0 ∨ (!₂[x,y]:P) t=s t := by
    intro t; fin_cases t
    · exact lx
    · exact ly
  have ca := corners 0 0 (.inl rfl) (.inl rfl)
  have cb := corners (s 0) 0 (.inr rfl) (.inl rfl)
  have cc := corners 0 (s 1) (.inl rfl) (.inr rfl)
  have cd := corners (s 0) (s 1) (.inr rfl) (.inr rfl)
  cases top
  · simp only [Bool.false_eq_true,↓reduceIte] at l r ⊢
    refine edgeFlat hn A X Y (s 0) (g j 0 0) (g j 0 1) (hs 0) c t hc ht circle chord bounds ?_ rad mt
      (by linarith only [corn l]) (by linarith only [corn r]) ?_ ?_ many
    · intro i hi; obtain ⟨x0,xs,y0,_⟩ := inside i hi; exact ⟨x0,xs,y0⟩
    · intro i hi hx hy l
      apply exclude i hi; intro t; fin_cases t
      · exact hx
      · exact .inl ⟨hy,l⟩
    · intro i hi ex
      obtain ⟨x0,xs,y0,ys⟩ := inside i hi
      rcases ex with h|h
      · apply blocked hs diag g cov j _ _ 0 1 r cb cd rfl (hs 1).ne i 1
        · intro k hk; linarith only [h k hk]
        · change 1*X i ≤ 1*s 0
          exact mul_le_mul_of_nonneg_left xs (by norm_num)
      · apply blocked hs diag g cov j _ _ 0 1 l ca cc rfl (hs 1).ne i (-1)
        · intro k hk; linarith only [h k hk]
        · change -1*X i ≤ -1*0
          exact mul_le_mul_of_nonpos_left x0 (by norm_num)
  · simp only [↓reduceIte] at l r ⊢
    refine edgeFlat hn A X (fun i => s 1-Y i) (s 0) (g j 0 0) (s 1-g j 0 1)
      (hs 0) c t hc ht circle chord bounds ?_ ?_ ?_ (by linarith only [corn l]) (by linarith only [corn r]) ?_ ?_ many
    · intro i hi; obtain ⟨x0,xs,_,ys⟩ := inside i hi; exact ⟨x0,xs,sub_nonneg.mpr ys⟩
    · intro i; linarith only [rad i]
    · intro i k; linarith only [mt i k]
    · intro i hi hx hy l
      apply exclude i hi; intro t; fin_cases t
      · exact hx
      · exact .inr ⟨(sub_eq_zero.mp hy).symm,sub_pos.mp l⟩
    · intro i hi ex
      obtain ⟨x0,xs,y0,ys⟩ := inside i hi
      rcases ex with h|h
      · apply blocked hs diag g cov j _ _ 0 1 r cd cb rfl (hs 1).ne' i 1
        · intro k hk; linarith only [h k hk]
        · change 1*X i ≤ 1*s 0
          exact mul_le_mul_of_nonneg_left xs (by norm_num)
      · apply blocked hs diag g cov j _ _ 0 1 l cc ca rfl (hs 1).ne' i (-1)
        · intro k hk; linarith only [h k hk]
        · change -1*X i ≤ -1*0
          exact mul_le_mul_of_nonpos_left x0 (by norm_num)

theorem boxInterior {s : Fin 2 → ℝ} (p : P)
    (x : 0 < p 0) (xx : p 0 < s 0) (y : 0 < p 1) (yy : p 1 < s 1) :
    p ∈ interior (box s) := by
  have c (a : Fin 2) : Continuous (fun z : P => z a) := by fun_prop
  apply mem_interior_iff_mem_nhds.mpr
  have evo (a : Fin 2) (ha : 0 < p a ∧ p a < s a) :
      ∀ᶠ z : P in 𝓝 p, 0 < z a ∧ z a < s a :=
    ((c a).tendsto _).eventually (Ioo_mem_nhds ha.1 ha.2)
  exact ((evo 0 ⟨x,xx⟩).and (evo 1 ⟨y,yy⟩)).mono fun _ hz => ⟨hz.1.1.le,hz.1.2.le,hz.2.1.le,hz.2.2.le⟩

omit [NeZero n] in
theorem forcedPiece {s : Fin 2 → ℝ} (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon n) (hB : (⋃ i,g i '' C i) = box s)
    (p : P) (j k : Fin 2) (ne : j ≠ k)
    (inside : g j p ∈ interior (box s)) (far : 1 < dist (g j p) (g k 0)) :
    p ∈ interior (C j) := by
  have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨i,rfl⟩; exact (vertex_dist n i).le
  have good : ∀ᶠ y in 𝓝 p, g j y ∈ box s :=
    ((g j).continuous.tendsto _).eventually (mem_interior_iff_mem_nhds.mp inside)
  have cont : Continuous (fun y => dist (g j y) (g k 0)) := (g j).continuous.dist continuous_const
  have miss : ∀ᶠ y in 𝓝 p, 1 < dist (g j y) (g k 0) :=
    (cont.tendsto _).eventually (lt_mem_nhds far)
  apply mem_interior_iff_mem_nhds.mpr
  apply (good.and miss).mono
  rintro y ⟨mem,gt⟩
  rw [←hB] at mem
  obtain ⟨b,w,hw,e⟩ := mem_iUnion.mp mem
  rcases (show b=j ∨ b=k by omega) with rfl|rfl
  · exact (g b).injective e ▸ hw
  · rw [←e,(g b).dist_eq] at gt
    have le : dist w (0:P) ≤ 1 := disk (by rw [←hA]; exact mem_iUnion.mpr ⟨b,hw⟩)
    exact False.elim (not_lt_of_ge le gt)

/-- For either type of small overlap, every finite collection of
preimages can be simultaneously avoided in every open ball. -/
def Negligible (S : Set P) : Prop := volume S=0 ∨ IsMeagre S

theorem rigidVolume (g : P ≃ᵢ P) (S : Set P) : volume (g '' S) = volume S := by
  rw [←EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  exact g.isometry.euclideanHausdorffMeasure_image S

theorem rigidPre (g : P ≃ᵢ P) (S : Set P) : volume (g ⁻¹' S) = volume S := by
  rw [←rigidVolume g (g ⁻¹' S),Set.image_preimage_eq _ g.surjective]

theorem avoid {S : Set P} (small : Negligible S) {ι : Type} [Finite ι] (g : ι → P ≃ᵢ P) :
    Dense {x | ∀ i, g i x ∉ S} := by
  rcases small with null|meagre
  · apply (volume : Measure P).dense_of_ae
    apply ae_all_iff.mpr
    intro i
    apply ae_iff.mpr
    simp only [not_not]
    exact (rigidPre (g i) S).trans null
  · apply dense_of_mem_residual
    change ∀ᶠ x in residual P, ∀ i, g i x ∉ S
    apply Filter.eventually_all.mpr
    intro i
    exact IsMeagre.preimage_of_isOpenMap (g i).continuous (g i).toHomeomorph.isOpenMap meagre

theorem thinInter {A B : Set P} (small : Negligible (A ∩ B)) :
    Disjoint (interior A) (interior B) := by
  apply Set.disjoint_left.mpr
  intro x ha hb
  have dense := avoid small (fun _ : Unit => IsometryEquiv.refl P)
  have both : ∀ᶠ y in 𝓝 x, y ∈ A ∩ B :=
    inter_mem (mem_interior_iff_mem_nhds.mp ha) (mem_interior_iff_mem_nhds.mp hb)
  obtain ⟨y,hy,hit⟩ := ((mem_closure_iff_frequently.mp (dense x)).and_eventually both).exists
  exact hy () hit

theorem thinClosed {A B : Set P} (ca : IsClosed A) (cb : IsClosed B)
    (disj : Disjoint (interior A) (interior B)) : Negligible (A ∩ B) := by
  right
  apply IsNowhereDense.isMeagre
  change interior (closure (A ∩ B)) = ∅
  rw [(ca.inter cb).closure_eq,interior_inter]
  exact Set.disjoint_iff_inter_eq_empty.mp disj

def score (A : Set P) (x : P) := A.indicator (fun _ => (1:ℝ)) x

theorem scorePos (A : Set P) (x : P) : 0 ≤ score A x := by
  by_cases hx : x ∈ A <;> simp [score,hx]

theorem scoreMono {A B : Set P} {x y : P} (h : x ∈ A → y ∈ B) :
    score A x ≤ score B y := by
  by_cases p : x ∈ A
  · simp [score,p,h p]
  · simpa [score,p] using scorePos B y

def walk (u : P ≃ᵢ P) : ℕ → P ≃ᵢ P
  | 0 => IsometryEquiv.refl P
  | i+1 => (walk u i).trans u

def visits (A : Set P) (f : ℕ → P ≃ᵢ P) (m : ℕ) (x : P) : ℝ :=
  ∑ i ∈ Finset.range m, score A (f i x)

theorem scoreStep {A B : Set P} (C : Fin 2 → Set P) (g : Fin 2 → P ≃ᵢ P)
    (hA : (⋃ i,C i) = A) (hB : (⋃ i,g i '' C i) = B) (x : P)
    (hit : g 1 x ∉ (g 0 '' C 0) ∩ (g 1 '' C 1)) :
    score A x + score (C 0) ((g 0).symm (g 1 x)) ≤ score B (g 1 x) + score (C 0) x := by
  have left : score A x ≤ score (C 0) x + score (C 1) x := by
    by_cases h : x ∈ A
    · have h' := h; rw [←hA] at h'
      obtain ⟨i,hi⟩ := mem_iUnion.mp h'
      rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
      · apply le_add_of_le_of_nonneg (scoreMono (fun _ => hi)) (scorePos _ _)
      · apply le_add_of_nonneg_of_le (scorePos _ _) (scoreMono (fun _ => hi))
    · have z : score A x=0 := by simp [score,h]
      rw [z]; exact add_nonneg (scorePos _ _) (scorePos _ _)
  have right : score (C 0) ((g 0).symm (g 1 x)) + score (C 1) x ≤ score B (g 1 x) := by
    by_cases p : (g 0).symm (g 1 x) ∈ C 0
    · have q : g 1 x ∈ g 0 '' C 0 := ⟨_,p,(g 0).apply_symm_apply _⟩
      have inside : g 1 x ∈ B := by rw [←hB]; exact mem_iUnion.mpr ⟨0,q⟩
      have miss : x ∉ C 1 := fun k => hit ⟨q,x,k,rfl⟩
      simp [score,p,inside,miss]
    · have z : score (C 0) ((g 0).symm (g 1 x))=0 := by simp [score,p]
      rw [z,zero_add]; apply scoreMono
      intro h; rw [←hB]; exact mem_iUnion.mpr ⟨1,x,h,rfl⟩
  linarith only [left,right]

/-- Telescoping costs one extra visit. Indicator functions of the
pieces occur only pointwise and never have to be integrated. -/
theorem telescope {A B : Set P} (C : Fin 2 → Set P) (g : Fin 2 → P ≃ᵢ P)
    (hA : (⋃ i,C i) = A) (hB : (⋃ i,g i '' C i) = B) (x : P)
    (u : P ≃ᵢ P) (hu : u=(g 1).trans (g 0).symm) (m : ℕ)
    (miss : ∀ i < m, g 1 (walk u i x) ∉ (g 0 '' C 0) ∩ (g 1 '' C 1)) :
    visits A (walk u) m x + score (C 0) (walk u m x) ≤
    visits B (fun i => (walk u i).trans (g 1)) m x + score (C 0) x := by
  induction m with
  | zero => simp [visits,walk]; exact le_rfl
  | succ m ih =>
    have prev := ih (fun i hi => miss i (by omega))
    have step := scoreStep C g hA hB (walk u m x) (miss m (by omega))
    have next : walk u (m+1) x=(g 0).symm (g 1 (walk u m x)) := by
      change u (walk u m x)=_
      rw [hu]; rfl
    unfold visits at prev ⊢
    rw [Finset.sum_range_succ,Finset.sum_range_succ,next]
    simp only [IsometryEquiv.trans_apply] at *
    linarith only [prev,step]

theorem visitsBound {A B : Set P} (C : Fin 2 → Set P) (g : Fin 2 → P ≃ᵢ P)
    (hA : (⋃ i,C i) = A) (hB : (⋃ i,g i '' C i) = B)
    (ca : IsClosed A) (cb : IsClosed B)
    (small : Negligible ((g 0 '' C 0) ∩ (g 1 '' C 1)))
    (u : P ≃ᵢ P) (hu : u=(g 1).trans (g 0).symm) (m : ℕ) (x : P) :
    visits (interior A) (walk u) m x ≤
    visits B (fun i => (walk u i).trans (g 1)) m x + score A x := by
  let f (i : ℕ) := (walk u i).trans (g 1)
  have src : ∀ᶠ y in 𝓝 x, ∀ i : Fin m, walk u i x ∈ interior A → walk u i y ∈ A := by
    apply Filter.eventually_all.mpr; intro i
    by_cases h : walk u i x ∈ interior A
    · have w := ((walk u i).continuous.tendsto x).eventually (mem_interior_iff_mem_nhds.mp h)
      exact w.mono (fun _ p _ => p)
    · exact Filter.Eventually.of_forall (fun _ k => (h k).elim)
  have dst : ∀ᶠ y in 𝓝 x, ∀ i : Fin m, f i y ∈ B → f i x ∈ B := by
    apply Filter.eventually_all.mpr; intro i
    by_cases h : f i x∈B
    · exact Filter.Eventually.of_forall (fun _ _ => h)
    · have w := (cb.preimage (f i).continuous).isOpen_compl.mem_nhds h
      filter_upwards [w] with y hy; exact fun p => (hy p).elim
  have old : ∀ᶠ y in 𝓝 x, y∈A → x∈A := by
    by_cases h : x∈A
    · exact Filter.Eventually.of_forall (fun _ _ => h)
    · filter_upwards [ca.isOpen_compl.mem_nhds h] with y hy; exact fun p => (hy p).elim
  have den := avoid small (fun i : Fin m => f i)
  obtain ⟨y,hy,sa,sb,sc⟩ := ((mem_closure_iff_frequently.mp (den x)).and_eventually (src.and (dst.and old))).exists
  have tel := telescope C g hA hB y u hu m (fun i hi => hy ⟨i,hi⟩)
  have low : visits (interior A) (walk u) m x ≤ visits A (walk u) m y :=
    Finset.sum_le_sum (fun i hi => scoreMono (sa ⟨i,Finset.mem_range.mp hi⟩))
  have top : visits B f m y ≤ visits B f m x :=
    Finset.sum_le_sum (fun i hi => scoreMono (sb ⟨i,Finset.mem_range.mp hi⟩))
  have one : score (C 0) y ≤ score A x :=
    scoreMono (fun h => sc (by rw [←hA]; exact mem_iUnion.mpr ⟨0,h⟩))
  exact low.trans ((le_add_of_nonneg_right (scorePos _ _)).trans (tel.trans (add_le_add top one)))

theorem scoreIntegral {A : Set P} (ma : MeasurableSet A) (fa : volume A ≠ ∞) (g : P ≃ᵢ P) :
    Integrable (fun x => score A (g x)) volume ∧
      (∫ x, score A (g x) ∂volume) = (volume A).toReal := by
  have eq : (fun x => score A (g x)) = (g ⁻¹' A).indicator (fun _ => (1:ℝ)) := by
    funext x; by_cases h : g x ∈ A <;> simp [score,h]
  rw [eq]
  have pre := ma.preimage g.continuous.measurable
  constructor
  · apply (integrable_indicator_iff pre).mpr
    exact integrableOn_const (by rw [rigidPre]; exact fa)
  · rw [integral_indicator_const _ pre,smul_eq_mul,mul_one]
    change (volume (g ⁻¹' A)).toReal=_
    rw [rigidPre]

theorem visitsIntegral {A : Set P} (ma : MeasurableSet A) (fa : volume A ≠ ∞)
    (f : ℕ → P ≃ᵢ P) (m : ℕ) :
    Integrable (visits A f m) volume ∧
      (∫ x, visits A f m x ∂volume) = m*(volume A).toReal := by
  let F (i : ℕ) (x : P) := score A (f i x)
  have it : ∀ i ∈ Finset.range m, Integrable (F i) volume :=
    fun i _ => (scoreIntegral ma fa (f i)).1
  constructor
  · exact integrable_finsetSum _ it
  · change (∫ x, ∑ i ∈ Finset.range m, F i x ∂volume) = _
    rw [integral_finsetSum _ it]
    have eq (i : ℕ) : (∫ x, F i x ∂volume) = (volume A).toReal :=
      (scoreIntegral ma fa (f i)).2
    simp [eq]

/-- A two-motion cover cannot decrease area if the images overlap
only on a null or meagre set. The subsets themselves can be arbitrary. -/
theorem twoAreaLe {A B : Set P} (C : Fin 2 → Set P) (g : Fin 2 → P ≃ᵢ P)
    (hA : (⋃ i,C i) = A) (hB : (⋃ i,g i '' C i) = B)
    (ca : IsClosed A) (cb : IsClosed B)
    (fa : volume A ≠ ∞) (fb : volume B ≠ ∞) (bd : volume (frontier A)=0)
    (small : Negligible ((g 0 '' C 0) ∩ (g 1 '' C 1))) :
    volume A ≤ volume B := by
  let u := (g 1).trans (g 0).symm
  have ia : volume (interior A)=volume A := measure_interior_of_null_frontier bd
  have count (m : ℕ) : m*(volume A).toReal ≤ m*(volume B).toReal+(volume A).toReal := by
    have old := visitsIntegral (isOpen_interior (s:=A)).measurableSet (by rw [ia]; exact fa) (walk u) m
    have new := visitsIntegral cb.measurableSet fb (fun i => (walk u i).trans (g 1)) m
    have xtra : Integrable (score A) volume ∧ (∫ x, score A x ∂volume) = (volume A).toReal :=
      scoreIntegral ca.measurableSet fa (IsometryEquiv.refl P)
    have h := integral_mono old.1 (new.1.add xtra.1) (visitsBound C g hA hB ca cb small u rfl m)
    simp only [Pi.add_apply] at h
    rw [integral_add new.1 xtra.1,old.2,new.2,xtra.2,ia] at h
    exact h
  apply (ENNReal.toReal_le_toReal fa fb).mp
  by_contra! h
  obtain ⟨m,hm⟩ := exists_nat_gt ((volume A).toReal / ((volume A).toReal - (volume B).toReal))
  have gap := (div_lt_iff₀ (sub_pos.mpr h)).mp hm
  linarith only [gap,count m]

/-- Exact area for two isometries, with no measurability assumptions on
either piece. The source and target can be any finite-area closed sets
with null frontiers. Their respective overlaps may independently be
null or meagre. -/
theorem twoArea {A B : Set P} (C : Fin 2 → Set P) (g : Fin 2 → P ≃ᵢ P)
    (hA : (⋃ i,C i) = A) (hB : (⋃ i,g i '' C i) = B)
    (ca : IsClosed A) (cb : IsClosed B)
    (fa : volume A ≠ ∞) (fb : volume B ≠ ∞)
    (ba : volume (frontier A)=0) (bb : volume (frontier B)=0)
    (pre : Negligible (C 0 ∩ C 1)) (post : Negligible ((g 0 '' C 0) ∩ (g 1 '' C 1))) :
    volume A = volume B := by
  apply le_antisymm (twoAreaLe C g hA hB ca cb fa fb ba post)
  have back (i : Fin 2) : (g i).symm '' (g i '' C i)=C i := by ext x; simp
  apply twoAreaLe (fun i => g i '' C i) (fun i => (g i).symm) hB _ cb ca fb fa bb
  · simpa only [back] using pre
  · simpa only [back] using hA

/-- When a nonempty open patch has both possible preimages already in
the interiors of the wrong pieces, its entire area would
come from the overlap of the two source pieces. -/
theorem missedPatch {s : Fin 2 → ℝ} (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hB : (⋃ i,g i '' C i) = box s)
    (closed : Pairwise fun i j => Negligible (C i ∩ C j))
    (p : P) (inside : p ∈ interior (box s))
    (miss0 : (g 0).symm p ∈ interior (C 1)) (miss1 : (g 1).symm p ∈ interior (C 0)) :
    False := by
  have owned : ∀ᶠ y in 𝓝 p, ∀ i j, i ≠ j → (g i).symm y ∈ interior (C j) := by
    apply Filter.eventually_all.mpr; intro i
    apply Filter.eventually_all.mpr; intro j
    by_cases ne : i=j
    · exact Filter.Eventually.of_forall (fun _ bad => (bad ne).elim)
    have h : (g i).symm p ∈ interior (C j) := by
      rcases (show (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact miss0
      · exact miss1
    have ev := ((g i).symm.continuous.tendsto p).eventually (isOpen_interior.mem_nhds h)
    exact ev.mono (fun _ e _ => e)
  have dense := avoid (closed (by decide : (0:Fin 2)≠1)) (fun i => (g i).symm)
  have yes : ∀ᶠ y in 𝓝 p, y ∈ box s := mem_interior_iff_mem_nhds.mp inside
  obtain ⟨y,hy,mem,other⟩ := ((mem_closure_iff_frequently.mp (dense p)).and_eventually (yes.and owned)).exists
  rw [←hB] at mem
  obtain ⟨i,z,hz,e⟩ := mem_iUnion.mp mem
  have hit : (g i).symm y ∈ C i := by rw [←e,IsometryEquiv.symm_apply_apply]; exact hz
  rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
  · exact hy 0 ⟨hit,interior_subset (other 0 1 (by decide))⟩
  · exact hy 1 ⟨interior_subset (other 1 0 (by decide)),hit⟩

/-- Both motions preserve distance from the central vertical line to
each other, and differ by a fixed translation in the vertical coordinate. -/
def Aligned (g : Fin 2 → P ≃ᵢ P) (c d : ℝ) :=
  ∀ z, g 1 z 1 = g 0 z 1 + d ∧ (g 1 z 0-c)^2 = (g 0 z 0-c)^2

theorem balanced {s : Fin 2 → ℝ} (g : Fin 2 → P ≃ᵢ P) (c t : ℝ) (ht : 0<t)
    (A B : Finset (ZMod n)) (sep : Disjoint A B)
    (total : (Finset.univ : Finset (ZMod n)) ⊆ A ∪ B)
    (bot : Flat A (fun i => g 0 (vertex n i.val) 0) (fun i => g 0 (vertex n i.val) 1)
      (s 0) (g 0 0 0) (g 0 0 1) c t)
    (top : Flat B (fun i => g 1 (vertex n i.val) 0) (fun i => s 1-g 1 (vertex n i.val) 1)
      (s 0) (g 1 0 0) (s 1-g 1 0 1) c t) :
    Aligned g c (g 1 0 1-g 0 0 1) := by
  obtain ⟨_,_,a0,_,_,_,_,i,hi,j,hj,xe,ye,ze⟩ := bot
  obtain ⟨_,_,a1,_,_,up,low,_⟩ := top
  have bi := low i (fun h => Finset.disjoint_left.mp sep hi h)
  have bj := up j ((Finset.mem_union.mp (total (Finset.mem_univ _))).resolve_left hj)
  let v := vertex n i.val
  let w := vertex n j.val
  change g 0 v 0=g 0 w 0 at xe
  change g 0 v 1=g 0 0 1+t at ye
  change g 0 w 1=g 0 0 1-t at ze
  have gap : g 1 0 1+t ≤ g 1 v 1 := by dsimp [v]; linarith only [bi]
  have gap' : g 1 w 1 ≤ g 1 0 1-t := by dsimp [w]; linarith only [bj]
  have pair (x y : P) :
      (g 1 x 0-g 1 y 0)^2+(g 1 x 1-g 1 y 1)^2=
      (g 0 x 0-g 0 y 0)^2+(g 0 x 1-g 0 y 1)^2 := by
    rw [←dist_sq,←dist_sq,(g 1).dist_eq,(g 0).dist_eq]
  have line := pair v w
  rw [xe,ye,ze] at line
  have dy : g 1 v 1 - g 1 w 1 = 2*t := by
    have le : 2*t ≤ g 1 v 1 - g 1 w 1 := by linarith
    nlinarith only [line,le,ht,sq_nonneg (g 1 v 0-g 1 w 0)]
  have y1 : g 1 v 1 = g 1 0 1+t := by linarith
  have z1 : g 1 w 1 = g 1 0 1-t := by linarith
  have x1 : g 1 v 0 = g 1 w 0 := by
    rw [dy] at line
    apply sub_eq_zero.mp
    nlinarith only [line]
  intro z
  have a := pair z v
  have b := pair z w
  rw [xe,ye,x1,y1] at a
  rw [ze,z1] at b
  have y : g 1 z 1 = g 0 z 1 + (g 1 0 1-g 0 0 1) := by
    apply mul_left_cancel₀ ht.ne'
    linarith only [a,b]
  refine ⟨y,?_⟩
  have center := pair z 0
  rw [y,a0,a1] at center; linarith only [center]

theorem flatPair (hn : 5 ≤ n) {s : Fin 2 → ℝ} (hs : ∀ a, 0<s a)
    (diag : 4 < (s 0)^2+(s 1)^2) (c t : ℝ) (hc : 0<c) (ht : 0<t)
    (circle : c^2+t^2=1) (chord : (2*c)^2=2+2*Real.cos (2*π/n))
    (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon n) (hB : (⋃ i,g i '' C i) = box s)
    (disj : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j)))
    (pa : (!₂[0,0] : P) ∈ g 0 '' regularPolygon n)
    (pb : (!₂[s 0,0] : P) ∈ g 0 '' regularPolygon n)
    (pc : (!₂[0,s 1] : P) ∈ g 1 '' regularPolygon n)
    (pd : (!₂[s 0,s 1] : P) ∈ g 1 '' regularPolygon n) :
    n%2=0 ∧ s 0=2*c ∧ g 0 0 0=c ∧ g 1 0 0=c ∧ g 0 0 1 ≤ t ∧ s 1-t ≤ g 1 0 1 ∧
    Aligned g c (g 1 0 1-g 0 0 1) := by
  have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩; exact (vertex_dist n j).le
  have cov (p : P) (hp : p ∈ box s) : ∃ i : Fin 2, dist p (g i 0) ≤ 1 ∧ p ∈ g i '' regularPolygon n := by
    rw [←hB] at hp
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hp
    have h : z ∈ regularPolygon n := by rw [←hA]; exact mem_iUnion.mpr ⟨i,hz⟩
    exact ⟨i,by rw [(g i).dist_eq]; exact disk h,z,h,rfl⟩
  let A := marks n s (g 0)
  let B := marks n s (g 1)
  have total : (Finset.univ : Finset (ZMod n)) ⊆ A ∪ B := markCover hn hs diag g C hA hB disj
  have low := Finset.card_le_card total
  rw [Finset.card_univ,ZMod.card] at low
  have card := Finset.card_union_add_card_inter A B
  have bot := flatPose hn hs diag c t hc ht circle chord g cov 0 false pa pb
  have top := flatPose hn hs diag c t hc ht circle chord g cov 1 true pc pd
  have left : 2*A.card ≤ n := by
    by_contra! h
    exact (ne_of_gt h) (bot h.le).1
  have right : 2*B.card ≤ n := by
    by_contra! h
    exact (ne_of_gt h) (top h.le).1
  have sep : Disjoint A B := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
  have b := bot (show n ≤ 2*A.card by omega)
  have u := top (show n ≤ 2*B.card by omega)
  have tt : s 1-g 1 0 1 ≤ t := u.2.2.2.2.1
  have even : n%2=0 := by have := b.1; omega
  exact ⟨even,b.2.1,b.2.2.1,u.2.2.1,b.2.2.2.2.1,by linarith only [tt],balanced g c t ht A B sep total b u⟩

theorem nearSide {c t w b u v a : ℝ} (circle : c^2+t^2=1) (ht : 0<t)
    (hw : 0<w) (below : u < b-t) (above : a+t < v) :
    ∃ x : ℝ, 0<x ∧ x<w ∧ 1 < (x-c)^2+(u-b)^2 ∧ 1 < (x-c)^2+(v-a)^2 := by
  have far (z : ℝ) (hz : t^2<z^2) :
      ∀ᶠ x in 𝓝[>] (0:ℝ), 1 < (x-c)^2+z^2 := by
    have cont : Continuous (fun x => (x-c)^2+z^2) := by fun_prop
    have f : 1 < (0-c)^2+z^2 := by linarith only [circle,hz]
    exact cont.continuousWithinAt.eventually (lt_mem_nhds f)
  have lo : ∀ᶠ x in 𝓝[>] (0:ℝ), 0<x := self_mem_nhdsWithin
  have up : ∀ᶠ x in 𝓝[>] (0:ℝ), x<w := (eventually_lt_nhds hw).filter_mono nhdsWithin_le_nhds
  exact (lo.and (up.and ((far (u-b) (by nlinarith only [below,ht])).and
    (far (v-a) (by nlinarith only [above,ht]))))).exists

omit [NeZero n] in
theorem forceCoord {s : Fin 2 → ℝ} (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon n) (hB : (⋃ i,g i '' C i) = box s)
    (p : P) (j k : Fin 2) (ne : j ≠ k) {c : ℝ} (sw : s 0=2*c)
    (other : g k 0 0=c) {x y : ℝ} (xl : 0<x) (xr : x<s 0)
    (yl : 0<y) (yr : y<s 1) (xx : (g j p 0-c)^2=(x-c)^2) (yy : g j p 1=y)
    (far : 1 < (x-c)^2+(y-g k 0 1)^2) : p ∈ interior (C j) := by
  apply forcedPiece g C hA hB p j k ne
  · have less : (x-c)^2<c^2 := by
      rw [sw] at xr
      nlinarith only [mul_pos xl (sub_pos.mpr xr)]
    apply boxInterior
    · nlinarith only [xx,less,xl,xr,sw]
    · nlinarith only [xx,less,xl,xr,sw]
    · rwa [yy]
    · rwa [yy]
  · have u : 1 < dist (g j p) (g k 0)^2 := by
      rw [dist_sq,other,xx,yy]; exact far
    nlinarith only [u,dist_nonneg (x:=g j p) (y:=g k 0)]

omit [NeZero n] in
theorem impossibleShift {s : Fin 2 → ℝ} (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon n) (hB : (⋃ i,g i '' C i) = box s)
    (disj : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j)))
    (c t d : ℝ) (hc : 0<c) (ht : 0<t) (circle : c^2+t^2=1) (sw : s 0=2*c)
    (x0 : g 0 0 0=c) (x1 : g 1 0 0=c) (y0 : g 0 0 1 ≤ t) (y1 : s 1-t ≤ g 1 0 1)
    (eq : d=g 1 0 1-g 0 0 1) (align : Aligned g c d)
    (tall : 8*t<3*s 1)
    (cl : s 1≤3*t → Pairwise fun i j => Negligible (C i ∩ C j)) :
    False := by
  have hw : 0 < s 0 := by linarith only [hc,sw]
  have pos : 0<d := by linarith only [eq,y0,y1,tall,ht]
  have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨i,rfl⟩; exact (vertex_dist n i).le
  have span (y : ℝ) (lo : 0 ≤ y) (hi : y ≤ s 1) :
      (g 0 0 1-t ≤ y ∧ y ≤ g 0 0 1+t) ∨ (g 1 0 1-t ≤ y ∧ y ≤ g 1 0 1+t) := by
    have mem : (!₂[0,y] : P) ∈ box s := ⟨le_rfl,hw.le,lo,hi⟩
    rw [←hB] at mem
    obtain ⟨j,z,hz,e⟩ := mem_iUnion.mp mem
    have cov : dist (!₂[0,y] : P) (g j 0) ≤ 1 := by
      rw [←e,(g j).dist_eq]
      exact disk (by rw [←hA]; exact mem_iUnion.mpr ⟨j,hz⟩)
    have bd := pow_le_pow_left₀ dist_nonneg cov 2
    rw [dist_sq,one_pow] at bd
    change (0-g j 0 0)^2+(y-g j 0 1)^2 ≤ 1 at bd
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · rw [x0] at bd; left
      constructor <;> nlinarith only [bd,circle,ht]
    · rw [x1] at bd; right
      constructor <;> nlinarith only [bd,circle,ht]
  have y0' : -t ≤ g 0 0 1 := by
    rcases span 0 le_rfl (by linarith) with h|h <;> linarith
  have y1' : g 1 0 1 ≤ s 1+t := by
    rcases span (s 1) (by linarith) le_rfl with h|h <;> linarith
  let m := (g 0 0 1+g 1 0 1)/2
  have ml : 0 < m := by unfold m; linarith
  have mr : m<s 1 := by unfold m; linarith
  have bound : d≤2*t := by
    rcases span m ml.le mr.le with h|h <;> unfold m at h <;> linarith
  by_cases large : t<d
  · have interval : max 0 (g 0 0 1+t-d) < min (s 1-d) (g 1 0 1-t) := by
      apply max_lt <;> apply lt_min <;> linarith
    obtain ⟨y,lo,hi⟩ := exists_between interval
    obtain ⟨l,f⟩ := max_lt_iff.mp lo
    obtain ⟨r,k⟩ := lt_min_iff.mp hi
    obtain ⟨x,xl,xr,fa,fb⟩ := nearSide (v:=y+d) (a:=g 0 0 1) circle ht hw k (by linarith)
    let p := (g 0).symm (!₂[x,y])
    have xp : g 0 p 0=x := by simp [p]
    have yp : g 0 p 1=y := by simp [p]
    have h0 := forceCoord g C hA hB p 0 1 (by decide) sw x1 xl xr l (by linarith)
      (by rw [xp]) yp fa
    have h1 := forceCoord g C hA hB p 1 0 (by decide) sw x0 xl xr
      (show 0<y+d by linarith) (by linarith) (by rw [(align p).2,xp])
      (by rw [(align p).1,yp]) fb
    exact Set.disjoint_left.mp (disj (by decide : (0:Fin 2)≠1)) h0 h1
  · have below : m-d < g 1 0 1-t := by unfold m; linarith
    have above : g 0 0 1+t < m+d := by unfold m; linarith
    obtain ⟨x,xl,xr,fa,fb⟩ := nearSide circle ht hw below above
    let p : P := !₂[x,m]
    have inside : p ∈ interior (box s) := boxInterior p xl xr ml mr
    apply missedPatch g C hB (cl (by linarith)) p inside
    · have xp : g 0 ((g 0).symm p) 0=x := by rw [IsometryEquiv.apply_symm_apply]; rfl
      have yp : g 0 ((g 0).symm p) 1=m := by rw [IsometryEquiv.apply_symm_apply]; rfl
      exact forceCoord g C hA hB _ 1 0 (by decide) sw x0 xl xr
        (show 0 < m+d by linarith) (by unfold m; linarith) (by rw [(align _).2,xp])
        (by rw [(align _).1,yp]) fb
    · have xp : g 1 ((g 1).symm p) 0=x := by rw [IsometryEquiv.apply_symm_apply]; rfl
      have yp : g 1 ((g 1).symm p) 1=m := by rw [IsometryEquiv.apply_symm_apply]; rfl
      exact forceCoord g C hA hB _ 0 1 (by decide) sw x1 xl xr
        (show 0 < m-d by unfold m; linarith) (by linarith) (by rw [←(align _).2,xp])
        (by linarith only [(align ((g 1).symm p)).1,yp]) fa

theorem areaFlat (hn : 6 ≤ n) {s : Fin 2 → ℝ} (hs : ∀ a, 0<s a)
    (area : volume (regularPolygon n) ≤ volume (box s)) : 2.32 < s 0*s 1 := by
  have bound : volume (Metric.closedBall (0:P) 0.86) ≤ volume (box s) := by
    apply (measure_mono (innerDisk (n:=n) (by omega) (R:=0.86) ?_)).trans area
    let t := 2*π/n
    let c := Real.cos t
    have bound : t ≤ 2*π/6 := by
      exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by exact_mod_cast hn)
    have lo : 0.5 ≤ c := by
      have bnd : 0.5 ≤ Real.cos (2*π/6) := by
        rw [show 2*π/6=π/3 by ring,Real.cos_pi_div_three]; norm_num
      exact bnd.trans (Real.cos_le_cos_of_nonneg_of_le_pi (by unfold t; positivity)
        (by linarith [Real.pi_pos]) bound)
    change _ ≤ 1+c
    linarith only [lo]
  unfold box at bound
  rw [volumeRect,sub_zero,sub_zero,←ENNReal.ofReal_mul (hs 0).le,
    EuclideanSpace.volume_closedBall_fin_two,←ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 0.86),
    ←ENNReal.ofReal_mul (by positivity)] at bound
  have real := (ENNReal.ofReal_le_ofReal_iff (mul_pos (hs 0) (hs 1)).le).mp bound
  linarith [Real.pi_gt_d2]

/-- The apothem and half the edge length. The two numerical estimates
will be applied after the vertex count has forced even parity. -/
theorem flatNumbers {m : ℕ} (hm : 5 ≤ m) :
    ∃ c t : ℝ, 0<c ∧ 0<t ∧ c^2+t^2=1 ∧ (2*c)^2=2+2*Real.cos (2*π/m) ∧
      (6≤ m → 8*t*(2*c) < 3*2.32) ∧ (8≤ m → 3*t*(2*c) < 2.32) := by
  have pm : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  let a := π/m
  have pos : 0<a := by unfold a; positivity
  have upper : a<π/2 := by
    unfold a
    apply (div_lt_iff₀ pm).mpr
    have low : (5:ℝ) ≤ m := by exact_mod_cast hm
    nlinarith only [mul_le_mul_of_nonneg_left low Real.pi_pos.le,Real.pi_pos]
  have hc : 0<Real.cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],upper⟩
  have ht : 0<Real.sin a := Real.sin_pos_of_pos_of_lt_pi pos (by linarith [Real.pi_pos])
  have ct := Real.sin_two_mul a
  refine ⟨Real.cos a,Real.sin a,hc,ht,Real.cos_sq_add_sin_sq _,?_,?_,?_⟩
  · rw [show 2*π/m=2*a by unfold a; ring,Real.cos_two_mul]; ring
  · intro ge
    have low : (6:ℝ) ≤ m := by exact_mod_cast ge
    have ang : 2*a≤π/3 := by
      unfold a; field_simp; linarith only [low]
    have bound := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ang
    rw [Real.sin_pi_div_three] at bound
    have root : Real.sqrt 3 < 1.74 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
    linarith only [bound,ct,root]
  · intro ge
    have low : (8:ℝ) ≤ m := by exact_mod_cast ge
    have ang : 2*a≤π/4 := by
      unfold a; field_simp; linarith only [low]
    have bound := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]) ang
    rw [Real.sin_pi_div_four] at bound
    have root : Real.sqrt 2 < 1.42 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
    linarith only [bound,ct,root]

/-- Isometric exchange of the coordinate axes. -/
def axisSwap : P ≃ᵢ P where
  toFun p := !₂[p 1,p 0]
  invFun p := !₂[p 1,p 0]
  left_inv p := by ext a; fin_cases a <;> rfl
  right_inv p := by ext a; fin_cases a <;> rfl
  isometry_toFun := Isometry.of_dist_eq (by
    intro x y
    have e : dist (!₂[x 1,x 0] : P) (!₂[y 1,y 0])^2 = (dist x y)^2 := by
      rw [dist_sq,dist_sq]; exact add_comm _ _
    nlinarith only [e,dist_nonneg (x:=x) (y:=y),dist_nonneg (x:=(!₂[x 1,x 0] : P)) (y:=(!₂[y 1,y 0] : P))])

theorem swapBox (s : Fin 2 → ℝ) : axisSwap '' box s = box ![s 1,s 0] := by
  ext p
  constructor
  · rintro ⟨z,⟨a,b,c,d⟩,rfl⟩; exact ⟨c,d,a,b⟩
  · rintro ⟨a,b,c,d⟩
    exact ⟨axisSwap p,⟨c,d,a,b⟩,by ext i; fin_cases i <;> rfl⟩

theorem normalized (hm : 5 ≤ n) {s : Fin 2 → ℝ} (hs : ∀ a, 0<s a)
    (area : 2 < s 0*s 1) (cap : 6≤n → 2.32 < s 0*s 1)
    (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon n) (hB : (⋃ i,g i '' C i) = box s)
    (disj : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j)))
    (hex : n=6 → Pairwise fun i j => Negligible (C i ∩ C j))
    (pa : (!₂[0,0] : P) ∈ g 0 '' regularPolygon n)
    (pb : (!₂[s 0,0] : P) ∈ g 0 '' regularPolygon n)
    (pc : (!₂[0,s 1] : P) ∈ g 1 '' regularPolygon n)
    (pd : (!₂[s 0,s 1] : P) ∈ g 1 '' regularPolygon n) : False := by
  obtain ⟨c,t,hc,ht,unit,chord,span,special⟩ := flatNumbers hm
  have diag : 4 < (s 0)^2+(s 1)^2 := by nlinarith only [area,sq_nonneg (s 0-s 1)]
  obtain ⟨even,sw,x0,x1,y0,y1,al⟩ := flatPair hm hs diag c t hc ht unit chord
    g C hA hB disj pa pb pc pd
  have fit := cap (by omega)
  rw [sw] at fit
  have tall : 8*t<3*s 1 := by
    by_contra! h
    linarith only [span (by omega),fit,mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 2*c)]
  apply impossibleShift g C hA hB disj c t _ hc ht unit sw x0 x1 y0 y1 rfl al tall
  intro small
  by_cases six : n=6
  · exact hex six
  · linarith only [special (by omega),fit,mul_le_mul_of_nonneg_right small (by positivity : 0 ≤ 2*c)]

theorem orientFlat (hm : 5 ≤ n) {s u : Fin 2 → ℝ} (hu : ∀ a, 0<u a)
    (area : 2 < u 0*u 1) (cap : 6≤n → 2.32 < u 0*u 1) (F : P ≃ᵢ P) (boxEq : F '' box s = box u)
    (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon n) (hB : (⋃ i,g i '' C i) = box s)
    (disj : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j)))
    (hex : n=6 → Pairwise fun i j => Negligible (C i ∩ C j))
    (j k : Fin 2) (ne : j ≠ k)
    (pa : (!₂[0,0] : P) ∈ (g j).trans F '' regularPolygon n)
    (pb : (!₂[u 0,0] : P) ∈ (g j).trans F '' regularPolygon n)
    (pc : (!₂[0,u 1] : P) ∈ (g k).trans F '' regularPolygon n)
    (pd : (!₂[u 0,u 1] : P) ∈ (g k).trans F '' regularPolygon n) : False := by
  let σ : Fin 2 → Fin 2 := ![j,k]
  have surj : Function.Surjective σ := by
    intro i
    rcases (show i=j ∨ i=k by omega) with rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
  have inj := (Finite.injective_iff_surjective (f:=σ)).mpr surj
  let D := fun i => C (σ i)
  let f := fun i => (g (σ i)).trans F
  have old : (⋃ i,D i)=regularPolygon n := by
    rw [←hA]; ext p; simp only [mem_iUnion,D]
    constructor
    · rintro ⟨i,hi⟩; exact ⟨σ i,hi⟩
    · rintro ⟨i,hi⟩; obtain ⟨a,rfl⟩ := surj i; exact ⟨a,hi⟩
  have new : (⋃ i,f i '' D i) = box u := by
    rw [←boxEq,←hB]
    ext p; constructor
    · intro h; obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp h
      exact ⟨g (σ i) z,mem_iUnion.mpr ⟨σ i,z,hz,rfl⟩,rfl⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hy
      obtain ⟨a,rfl⟩ := surj i
      exact mem_iUnion.mpr ⟨a,z,hz,rfl⟩
  apply normalized hm hu area cap f D old new (fun _ _ h => disj (inj.ne h)) _ pa pb pc pd
  intro he
  exact fun _ _ h => hex he (inj.ne h)

/-- A rectangle of area at least the polygon area is already impossible
if the source interiors are disjoint. Only the hexagon requires extra
control over the source overlap. No target overlap condition is needed. -/
theorem thinRectangle {m : ℕ} (hm : 5 ≤ m) {s : Fin 2 → ℝ} (hs : ∀ a, 0<s a)
    (eq : volume (regularPolygon m) ≤ volume (box s))
    (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon m) (hB : (⋃ i,g i '' C i) = box s)
    (disj : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j)))
    (hex : m=6 → Pairwise fun i j => Negligible (C i ∩ C j)) : False := by
  let : NeZero m := ⟨by omega⟩
  have area := areaSmall hm hs eq
  have cap (ge : 6≤ m) := areaFlat ge hs eq
  have disk : regularPolygon m ⊆ Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨j,rfl⟩; exact (vertex_dist m j).le
  have cov (p : P) (hp : p ∈ box s) : ∃ i : Fin 2, dist p (g i 0) ≤ 1 ∧ p ∈ g i '' regularPolygon m := by
    rw [←hB] at hp
    obtain ⟨i,z,hz,rfl⟩ := mem_iUnion.mp hp
    have h : z ∈ regularPolygon m := by rw [←hA]; exact mem_iUnion.mpr ⟨i,hz⟩
    exact ⟨i,by rw [(g i).dist_eq]; exact disk h,z,h,rfl⟩
  obtain ⟨a,ha,pa⟩ := cov !₂[0,0] ⟨le_rfl,(hs 0).le,le_rfl,(hs 1).le⟩
  obtain ⟨b,hb,pb⟩ := cov !₂[s 0,0] ⟨(hs 0).le,le_rfl,le_rfl,(hs 1).le⟩
  obtain ⟨c,hc,pc⟩ := cov !₂[0,s 1] ⟨le_rfl,(hs 0).le,(hs 1).le,le_rfl⟩
  obtain ⟨d,hd,pd⟩ := cov !₂[s 0,s 1] ⟨(hs 0).le,le_rfl,(hs 1).le,le_rfl⟩
  have close {p q : P} {i k : Fin 2} (hp : dist p (g i 0) ≤ 1)
      (hq : dist q (g k 0) ≤ 1) (eq : i=k) : dist p q ^ 2 ≤ 4 := by
    subst k
    have hu := dist_triangle_right p q (g i 0)
    have h' : dist p q ≤ 2 := by linarith
    nlinarith [dist_nonneg (x := p) (y := q)]
  have ad : a≠d := by
    intro e; have h := close ha hd e
    rw [dist_sq] at h; change (0-s 0)^2+(0-s 1)^2≤4 at h
    nlinarith only [h,area,sq_nonneg (s 0-s 1)]
  have bc : b≠c := by
    intro e; have h := close hb hc e
    rw [dist_sq] at h; change (s 0-0)^2+(0-s 1)^2≤4 at h
    nlinarith only [h,area,sq_nonneg (s 0-s 1)]
  rcases (show a=b ∧ c=d ∨ a=c ∧ b=d by omega) with ⟨ab,cd⟩|⟨ac,bd⟩
  · rw [←ab] at pb; rw [cd] at pc
    exact orientFlat hm hs area cap (IsometryEquiv.refl P) (Set.image_id _) g C hA hB disj hex a d ad pa pb pc pd
  · rw [←ac] at pc; rw [bd] at pb
    have pos : ∀ i, 0 < (![s 1,s 0] : Fin 2 → ℝ) i := by
      intro i; fin_cases i
      · exact hs 1
      · exact hs 0
    have bound : 2 < s 1*s 0 := by rwa [mul_comm]
    have flip (i : Fin 2) (x y : ℝ) (hp : (!₂[x,y]:P) ∈ g i '' regularPolygon m) :
        (!₂[y,x]:P) ∈ (g i).trans axisSwap '' regularPolygon m := by
      obtain ⟨z,hz,e⟩ := hp
      refine ⟨z,hz,?_⟩
      change axisSwap (g i z)=_
      rw [e]; rfl
    exact orientFlat hm pos bound (by intro ge; change 2.32<s 1*s 0; rw [mul_comm]; exact cap ge) axisSwap (swapBox s) g C hA hB disj hex a d ad
      (flip _ _ _ pa) (flip _ _ _ pc) (flip _ _ _ pb) (flip _ _ _ pd)

theorem boxConvex (s : Fin 2 → ℝ) : Convex ℝ (box s) := by
  intro x hx y hy a b ha hb eq
  have coord (i : Fin 2) (l : 0 ≤ x i) (r : x i ≤ s i) (u : 0 ≤ y i) (v : y i ≤ s i) :
      0 ≤ (a • x+b • y) i ∧ (a • x+b • y) i ≤ s i := by
    change 0 ≤ a*x i+b*y i ∧ a*x i+b*y i ≤ s i
    exact ⟨add_nonneg (mul_nonneg ha l) (mul_nonneg hb u),
      by linarith only [mul_le_mul_of_nonneg_left r ha,mul_le_mul_of_nonneg_left v hb,
        congrArg (fun w : ℝ => w*s i) eq]⟩
  obtain ⟨x0,xs,x1,xt⟩ := hx
  obtain ⟨y0,ys,y1,yt⟩ := hy
  exact ⟨(coord 0 x0 xs y0 ys).1,(coord 0 x0 xs y0 ys).2,coord 1 x1 xt y1 yt⟩

theorem pairSmall (C : Fin 2 → Set P) (h : Negligible (C 0 ∩ C 1)) :
    Pairwise fun i j => Negligible (C i ∩ C j) := by
  intro i j ne
  rcases (show (i=0 ∧ j=1) ∨ (i=1 ∧ j=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · rwa [inter_comm]

/-- Two arbitrary subsets of a regular n-gon, n ≥ 5, cannot be moved
by two isometries to cover any rectangle if each overlap is either null
or meagre. No assumption on the area of the rectangle is needed. -/
theorem noTwoMotions {m : ℕ} (hm : 5 ≤ m) {s : Fin 2 → ℝ} (hs : ∀ a, 0<s a)
    (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon m) (hB : (⋃ i,g i '' C i) = box s)
    (pre : Negligible (C 0 ∩ C 1)) (post : Negligible ((g 0 '' C 0) ∩ (g 1 '' C 1))) :
    False := by
  have fa : volume (regularPolygon m) ≠ ∞ :=
    ((Set.finite_range _).isCompact_convexHull ℝ).measure_ne_top
  have fb : volume (box s) ≠ ∞ := by
    unfold box; rw [volumeRect]; finiteness
  have ba : volume (frontier (regularPolygon m))=0 :=
    (convex_convexHull ℝ _).addHaar_frontier (volume : Measure P)
  have bb := (boxConvex s).addHaar_frontier (volume : Measure P)
  have eq := twoArea C g hA hB (poly_closed m) (boxClosed s) fa fb ba bb pre post
  have p := pairSmall C pre
  exact thinRectangle hm hs eq.le g C hA hB (fun _ _ h => thinInter (p h)) (fun _ => p)

/-- In particular, two possibly disconnected closed pieces with
disjoint interiors before and after the moves are impossible, even
when their boundaries have positive area. -/
theorem noTwoClosed {m : ℕ} (hm : 5 ≤ m) {s : Fin 2 → ℝ} (hs : ∀ a, 0<s a)
    (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P) (cl : ∀ i, IsClosed (C i))
    (hA : (⋃ i,C i) = regularPolygon m) (hB : (⋃ i,g i '' C i) = box s)
    (pre : Disjoint (interior (C 0)) (interior (C 1)))
    (post : Disjoint (interior (g 0 '' C 0)) (interior (g 1 '' C 1))) :
    False := by
  have moved (i : Fin 2) : IsClosed (g i '' C i) := (g i).toHomeomorph.isClosedMap _ (cl i)
  exact noTwoMotions hm hs g C hA hB (thinClosed (cl 0) (cl 1) pre) (thinClosed (moved 0) (moved 1) post)

/-- No two-set partition, even into nonmeasurable sets, can be moved
to a partition of a rectangle. -/
theorem noTwoPartitions {m : ℕ} (hm : 5 ≤ m) {s : Fin 2 → ℝ} (hs : ∀ a, 0<s a)
    (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon m) (hB : (⋃ i,g i '' C i) = box s)
    (pre : Disjoint (C 0) (C 1)) (post : Disjoint (g 0 '' C 0) (g 1 '' C 1)) :
    False := by
  apply noTwoMotions hm hs g C hA hB
  · left; rw [Set.disjoint_iff_inter_eq_empty.mp pre,measure_empty]
  · left; rw [Set.disjoint_iff_inter_eq_empty.mp post,measure_empty]

/-- For one particular arrangement the pairwise overlaps are all null,
or all meagre. The choice may differ between the two arrangements. -/
def SmallOverlaps {k : ℕ} (C : Fin k → Set P) : Prop :=
  (Pairwise fun i j => volume (C i ∩ C j)=0) ∨
  (Pairwise fun i j => IsMeagre (C i ∩ C j))

theorem smallClosed {k : ℕ} (C : Fin k → Set P) (closed : ∀ i, IsClosed (C i))
    (separate : Pairwise fun i j => Disjoint (interior (C i)) (interior (C j))) :
    SmallOverlaps C := by
  right
  intro i j ne
  apply IsNowhereDense.isMeagre
  change interior (closure (C i ∩ C j)) = ∅
  rw [((closed i).inter (closed j)).closure_eq,interior_inter]
  exact Set.disjoint_iff_inter_eq_empty.mp (separate ne)

theorem mergeSmall {k : ℕ} (C : Fin k → Set P) (σ : Fin k → Fin 2)
    (small : SmallOverlaps C) :
    Negligible ({x | ∃ i, σ i=0 ∧ x ∈ C i} ∩ {x | ∃ j, σ j=1 ∧ x ∈ C j}) := by
  let T (ij : {p : Fin k × Fin k // p.1 ≠ p.2}) := C ij.val.1 ∩ C ij.val.2
  have sub : {x | ∃ i, σ i=0 ∧ x ∈ C i} ∩ {x | ∃ j, σ j=1 ∧ x ∈ C j} ⊆ ⋃ ij, T ij := by
    rintro x ⟨⟨i,hi,xi⟩,⟨j,hj,xj⟩⟩
    have ne : i ≠ j := by rintro rfl; omega
    exact mem_iUnion.mpr ⟨⟨(i,j),ne⟩,xi,xj⟩
  rcases small with null|meagre
  · exact .inl (measure_mono_null sub (measure_iUnion_null (fun ij => null ij.property)))
  · exact .inr (IsMeagre.mono sub (isMeagre_iUnion (fun ij => meagre ij.property)))

/-- Every finite dissection with small overlaps uses at least three
distinct isometries, even if several pieces share a motion. -/
theorem distinctMotions {m k : ℕ} {s : Fin 2 → ℝ} (hn : 5 ≤ m) (hs : ∀ i, 0<s i)
    (C : Fin k → Set P) (g : Fin k → P ≃ᵢ P)
    (hA : (⋃ i,C i)=regularPolygon m) (pre : SmallOverlaps C)
    (hB : (⋃ i,g i '' C i)=box s) (post : SmallOverlaps (fun i => g i '' C i)) :
    3 ≤ (Finset.univ.image g).card := by
  have p : (0:P) ∈ box s := ⟨le_rfl,(hs 0).le,le_rfl,(hs 1).le⟩
  rw [←hB] at p
  obtain ⟨a,_⟩ := mem_iUnion.mp p
  have forbid (u : Fin 2 → P ≃ᵢ P) (eq : ∀ i, ∃ j, g i = u j) : False := by
    choose σ hit using eq
    let D (j : Fin 2) := {x : P | ∃ i, σ i=j ∧ x ∈ C i}
    have old : (⋃ j,D j) = regularPolygon m := by
      rw [←hA]; ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨j,i,_,hi⟩; exact ⟨i,hi⟩
      · rintro ⟨i,hi⟩; exact ⟨σ i,i,rfl,hi⟩
    have moved (j : Fin 2) : u j '' D j = {x : P | ∃ i, σ i=j ∧ x ∈ g i '' C i} := by
      ext x; constructor
      · rintro ⟨z,⟨i,hi,hz⟩,rfl⟩
        exact ⟨i,hi,z,hz,by rw [hit,hi]⟩
      · rintro ⟨i,hi,z,hz,rfl⟩
        exact ⟨z,⟨i,hi,hz⟩,by rw [hit,hi]⟩
    have target : (⋃ j,u j '' D j)=box s := by
      rw [←hB]; ext x
      simp only [mem_iUnion,moved,mem_ofPred_eq]
      constructor
      · rintro ⟨j,i,_,hi⟩; exact ⟨i,hi⟩
      · rintro ⟨i,hi⟩; exact ⟨σ i,i,rfl,hi⟩
    apply noTwoMotions hn hs u D old target (mergeSmall C σ pre)
    rw [moved,moved]
    exact mergeSmall _ σ post
  by_cases same : ∀ i, g i = g a
  · exact (forbid (fun _ => g a) (fun i => ⟨0,same i⟩)).elim
  push Not at same
  obtain ⟨b,hb⟩ := same
  by_cases two : ∀ i, g i = g a ∨ g i = g b
  · refine (forbid ![g a,g b] ?_).elim
    intro i
    rcases two i with l|r
    · exact ⟨0,l⟩
    · exact ⟨1,r⟩
  push Not at two
  obtain ⟨c,hca,hcb⟩ := two
  have sub : ({g c,g b,g a} : Finset (P ≃ᵢ P)) ⊆ Finset.univ.image g := by
    intro x h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl <;> exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  have le := Finset.card_le_card sub
  simpa [hca,hcb,hb] using le

/-- OMA polygonal dissections of a regular polygon into a rectangle
with positive side lengths require at least three pieces. -/
theorem atLeastThree {m k : ℕ} {s : Fin 2 → ℝ} (hm : 5 ≤ m) (hs : ∀ i, 0<s i)
    (h : DissectsInto (regularPolygon m) (box s) k) : 3≤k := by
  obtain ⟨C,g,poly,hA,pre,hB,post⟩ := h
  have cl (i) : IsClosed (C i) := (poly i).2.1 ▸ isClosed_closure
  have moved (i) : IsClosed (g i '' C i) := (g i).toHomeomorph.isClosedMap _ (cl i)
  have low := distinctMotions hm hs C g hA (smallClosed C cl pre) hB (smallClosed _ moved post)
  have upper := Finset.card_image_le (s:=Finset.univ) (f:=g)
  simp only [Finset.card_univ,Fintype.card_fin] at upper
  omega

#print axioms distinctMotions
#print axioms atLeastThree

#print axioms noTwoMotions
#print axioms noTwoClosed
#print axioms noTwoPartitions

#print axioms twoArea
end
end OMA.Rectangle
