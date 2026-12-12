import Opposite
import Tangent
import EightChoices

/-
No vertex can be sent to a corner under both motions when both figures
are covered. Overlap of the pieces is unrestricted.
-/

namespace OMA.Opposite
open OMA.S_oeis_a110312 OMA.TwoWitness Real Set Filter Topology
open scoped Classical
noncomputable section

/-- All coordinates are relative to the marked corner.
(a,b) is the centre, (u,v) the adjacent vertex, (D,0) the next corner. -/
theorem cornerNumbers (a b u v D d : ℝ)
    (rad : a^2+b^2=1) (adj : (u-a)^2+(v-b)^2=1)
    (positive : 0 < u^2+v^2) (small : u^2+v^2<2) (big : 2<D^2)
    (trace : u*(u-2*a)=0) (endpt : (D-a)^2+b^2≤1)
    (axis : ((1+d)*a)^2≤D^2)
    (face : (D-u)^2+(0-v)^2 ≤ (D-a)^2+b^2+1+2*d)
    (depthLe : d≤1) (even : d=1 → D^2 < 4-(u^2+v^2)) : False := by
  have large : 2 < (2*a)^2 := by linarith only [rad,big,endpt,sq_nonneg (D-2*a)]
  have ux : u=0 := by
    rcases mul_eq_zero.mp trace with h|h
    · exact h
    · have eq := sub_eq_zero.mp h
      rw [eq] at small
      linarith only [small,large,sq_nonneg v]
  subst u
  have vy : v=2*b := by
    have e : v*(v-2*b)=0 := by linarith only [rad,adj]
    rcases mul_eq_zero.mp e with h|h
    · rw [h] at positive; norm_num at positive
    · exact sub_eq_zero.mp h
  subst v
  have apos : 0 ≤ a*D := by linarith only [big,rad,endpt]
  have low : (1+d)*a^2 ≤ a*D := by
    have sq : ((1+d)*a^2)^2 ≤ (a*D)^2 := by
      linarith only [mul_le_mul_of_nonneg_right axis (sq_nonneg a)]
    nlinarith only [sq,apos]
  have eq : d=1 := by
    by_contra fail
    have neg := mul_pos (sub_pos.mpr (lt_of_le_of_ne depthLe fail)) positive
    linarith only [rad,face,low,neg,congrArg (fun r : ℝ => d*r) rad]
  rw [eq] at axis
  linarith only [rad,axis,even eq]

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem angleNumbers (hn : 5 ≤ n) : 0 < Real.cos (2*π/n) ∧ Real.cos (2*π/n)<1 := by
  let t := 2*π/n
  have l : 0 < t := by unfold t; positivity
  have bnd : (5:ℝ) ≤ n := by exact_mod_cast hn
  have r : t ≤ 1.3 := by
    unfold t; apply (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr
    linarith [Real.pi_lt_d2]
  have low : 0 < Real.cos t := by nlinarith only [Real.one_sub_sq_div_two_le_cos (x:= t),l,r]
  have high : Real.cos t < 1 := by
    have hh := Real.cos_le_one_sub_mul_cos_sq (show |t| ≤ π by rw [abs_of_pos l]; linarith [Real.pi_gt_three])
    have prod : 0 < 2/π^2*t^2 := by positivity
    linarith
  exact ⟨low,high⟩

theorem hasNeighbor (hn : 5 ≤ n) {s : ℝ} (g h : P ≃ᵢ P)
    (cover : ∀ z ∈ regularPolygon n, g z ∈ square s ∨ h z ∈ square s)
    (i : ZMod n) (corner : ∀ a : Fin 2, h (vertex n i.val) a = 0 ∨ h (vertex n i.val) a = s) :
    ∃ j : ZMod n, g (vertex n j.val) ∈ square s ∧
      dist (vertex n i.val) (vertex n j.val)^2=2-2*Real.cos (2*π/n) := by
  have a : dist (vertex n i.val) (vertex n (i+1).val)^2 = 2-2*Real.cos (2*π/n) := by
    have h := cyclicChord i 1 (by omega)
    rw [Nat.cast_one,Nat.cast_one,mul_one,dist_comm] at h; exact h
  have b : dist (vertex n i.val) (vertex n (i-1).val)^2 = 2-2*Real.cos (2*π/n) := by
    have h := cyclicChord (i-1) 1 (by omega)
    rw [Nat.cast_one,Nat.cast_one,mul_one,sub_add_cancel] at h; exact h
  rcases cover _ (regMem (i+1)) with e|e
  · exact ⟨i+1,e,a⟩
  rcases cover _ (regMem (i-1)) with f|f
  · exact ⟨i-1,f,b⟩
  have c := cyclicChord (i-1) 2 (by omega)
  rw [show i-1+(↑(2:ℕ):ZMod n)=i+1 by push_cast; ring,
    show 2*π*↑(2:ℕ)/n=2*(2*π/n) by norm_num; ring,Real.cos_two_mul] at c
  have pos (k : Fin 2) : 0 ≤ (h (vertex n (i+1).val) k-h (vertex n i.val) k)*
      (h (vertex n (i-1).val) k-h (vertex n i.val) k) := by
    have both : 0 ≤ h (vertex n (i+1).val) k ∧ h (vertex n (i+1).val) k ≤ s ∧
        0 ≤ h (vertex n (i-1).val) k ∧ h (vertex n (i-1).val) k ≤ s := by
      fin_cases k
      · exact ⟨e.1,e.2.1,f.1,f.2.1⟩
      · exact ⟨e.2.2.1,e.2.2.2,f.2.2⟩
    rcases corner k with l|r
    · rw [l,sub_zero,sub_zero]; exact mul_nonneg both.1 both.2.2.1
    · rw [r]; exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr both.2.1) (sub_nonpos.mpr both.2.2.2)
  rw [←h.dist_eq,dist_sq] at a b c
  obtain ⟨l,r⟩ := angleNumbers hn
  exfalso
  linarith only [a,b,c,pos 0,pos 1,mul_pos l (sub_pos.mpr r)]

theorem axes (p q : P) (j k : Fin 2) (ne : j ≠ k) :
    dist p q^2=(p j-q j)^2+(p k-q k)^2 := by
  rw [dist_sq]
  rcases (show j=0 ∧ k=1 ∨ j=1 ∧ k=0 by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · rfl
  · ring

theorem vetoAxis (hn : 5 ≤ n) {s : ℝ} (big : 2<s^2) (cap : 5*s^2≤16)
    (hex : n=6 → s^2<3) (g : P ≃ᵢ P) (i j : ZMod n)
    (adj : dist (vertex n i.val) (vertex n j.val)^2=2-2*Real.cos (2*π/n))
    (inside : g (vertex n i.val) ∈ square s) (next : g (vertex n j.val) ∈ square s)
    (near : ∀ᶠ p in 𝓝 (g (vertex n i.val)), p ∈ square s → p ∈ g '' regularPolygon n)
    (op : g ((-depth n) • vertex n i.val) ∈ square s)
    (x y : Fin 2) (ne : x≠y)
    (p : P) (px : (p x-g (vertex n i.val) x)^2=s^2)
    (py : p y=g (vertex n i.val) y) (hp : p ∈ g '' regularPolygon n) : False := by
  let v := g (vertex n i.val)
  let w := g (vertex n j.val)
  let c := g 0
  let a := c x-v x
  let b := c y-v y
  let u := w x-v x
  let r := w y-v y
  let D := p x-v x
  have rad : a^2+b^2=1 := by
    unfold a b c v; rw [←axes _ _ x y ne,g.dist_eq,dist_comm,vertex_dist]; norm_num
  have rad' : (u-a)^2+(r-b)^2=1 := by
    unfold u r a b w c v
    have eq (d e f : ℝ) : d-f-(e-f)=d-e := by ring
    rw [eq,eq,←axes _ _ x y ne,g.dist_eq,vertex_dist]; norm_num
  have len : u^2+r^2 = 2-2*Real.cos (2*π/n) := by
    unfold u r w v; rw [←axes _ _ x y ne,g.dist_eq,dist_comm]; exact adj
  have trace : u*(u-2*a)=0 := edgeTrace g i j adj inside next near x
  obtain ⟨hpos,hlt⟩ := angleNumbers hn
  have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
    apply convexHull_min _ (convex_closedBall _ _)
    rintro _ ⟨l,rfl⟩; exact (vertex_dist n l).le
  obtain ⟨z,hz,he⟩ := hp
  have pc : dist p c^2=(D-a)^2+b^2 := by
    rw [axes _ _ x y ne]
    change p y=v y at py
    rw [py]; unfold D a b; ring
  have pw : dist p w^2=(D-u)^2+(0-r)^2 := by
    rw [axes _ _ x y ne]
    change p y=v y at py
    rw [py]; unfold D u r; ring
  have endpt : (D-a)^2+b^2≤1 := by
    rw [←pc,←he,g.dist_eq]
    have dz : dist z (0:P) ≤ 1 := disk hz
    nlinarith only [dz,dist_nonneg (x:=z) (y:=0)]
  have face : (D-u)^2+(0-r)^2 ≤ (D-a)^2+b^2+1+2*depth n := by
    rw [←pw,←pc,←he]
    unfold w c; rw [g.dist_eq,g.dist_eq]; exact faceBound j hz
  have axis : ((1+depth n)*a)^2 ≤ D^2 := by
    let f := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    have ee := f.apply_lineMap (vertex n i.val) 0 (1+depth n)
    rw [AffineMap.lineMap_apply_module,AffineMap.lineMap_apply_module,smul_zero,add_zero,
      show 1-(1+depth n) = -depth n by ring] at ee
    have rel : g ((-depth n) • vertex n i.val) x - v x = (1+depth n)*a := by
      change g ((-depth n) • vertex n i.val) = (-depth n) • v + (1+depth n) • c at ee
      rw [ee]; change -depth n*v x+(1+depth n)*c x-v x=(1+depth n)*(c x-v x); ring
    have coords {q : P} (h : q ∈ square s) : 0 ≤ q x ∧ q x ≤ s := by
      fin_cases x
      · exact ⟨h.1,h.2.1⟩
      · exact h.2.2
    have le : D^2=s^2 := px
    rw [le,←rel]
    apply sq_le_sq' <;> unfold v <;> linarith only [coords op,coords inside]
  have de : D^2=s^2 := px
  apply cornerNumbers a b u r D (depth n) rad rad' (by linarith only [len,hlt])
    (by linarith only [len,hpos]) (by linarith only [de,big]) trace endpt axis face (depthInfo hn).2.1
  intro one
  linarith only [de,len,spacingWidth hn ((depthInfo hn).2.2 one) cap hex]

#print axioms vetoAxis
end
end OMA.Opposite

/-
A regular polygon and an equal-area square cannot cover each other
under two mutually inverse pairs of rigid motions. This rules out
arbitrary two-set rearrangements, with unrestricted overlaps.
The polygon with four sides is excluded throughout.
-/

namespace OMA.Opposite
open OMA.S_oeis_a110312 OMA.TwoWitness Real Set Filter Topology
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

theorem cornerVeto (hn : 5 ≤ n) {s : ℝ} (hs : 0<s) (big : 2<s^2)
    (cap : 5*s^2≤16) (hex : n=6 → s^2<3) (g h : P ≃ᵢ P)
    (old : ∀ z ∈ regularPolygon n, g z ∈ square s ∨ h z ∈ square s)
    (new : ∀ p ∈ square s, p ∈ g '' regularPolygon n ∨ dist p (h 0) ≤ 1)
    (i : ZMod n) (a : ∀ k : Fin 2, g (vertex n i.val) k=0 ∨ g (vertex n i.val) k=s)
    (b : ∀ k : Fin 2, h (vertex n i.val) k=0 ∨ h (vertex n i.val) k=s)
    (op : g ((-depth n) • vertex n i.val) ∈ square s) : False := by
  let v := g (vertex n i.val)
  obtain ⟨j,mem,adj⟩ := hasNeighbor hn g h old i b
  have far : 1 < dist v (h 0) := by
    apply cornerFar hs big v (g 0) (h 0) _ a
    · unfold v; rw [g.dist_eq]; exact vertex_dist _ _
    · intro p hp
      rcases new p hp with ⟨z,hz,rfl⟩|r
      · left; rw [g.dist_eq]
        have disk : regularPolygon n ⊆ Metric.closedBall (0:P) 1 := by
          apply convexHull_min _ (convex_closedBall _ _)
          rintro _ ⟨l,rfl⟩; exact (vertex_dist n l).le
        exact disk hz
      · exact .inr r
  have cont : Continuous (fun p : P => dist p (h 0)) := continuous_id.dist continuous_const
  have near : ∀ᶠ p in 𝓝 v, p ∈ square s → p ∈ g '' regularPolygon n :=
    ((cont.tendsto v).eventually (lt_mem_nhds far)).mono (fun p gt hp => (new p hp).resolve_right (not_le.mpr gt))
  have cp (k : Fin 2) : 0 ≤ v k ∧ v k ≤ s := by
    unfold v; rcases a k with e|e <;> rw [e] <;> constructor <;> linarith
  have cv : v ∈ square s := ⟨(cp 0).1,(cp 0).2,cp 1⟩
  let p : P := !₂[s-v 0,v 1]
  let q : P := !₂[v 0,s-v 1]
  have hp : p ∈ square s := ⟨sub_nonneg.mpr (cp 0).2,sub_le_self _ (cp 0).1,cp 1⟩
  have hq : q ∈ square s := ⟨(cp 0).1,(cp 0).2,sub_nonneg.mpr (cp 1).2,sub_le_self _ (cp 1).1⟩
  have span (k : Fin 2) : (s-v k-v k)^2=s^2 := by
    unfold v; rcases a k with e|e <;> rw [e] <;> ring
  rcases new p hp with pl|pr
  · exact vetoAxis hn big cap hex g i j adj cv mem near op 0 1 (by decide) p (span 0) rfl pl
  rcases new q hq with ql|qr
  · exact vetoAxis hn big cap hex g i j adj cv mem near op 1 0 (by decide) q (span 1) rfl ql
  have diag : dist p q ^ 2 = 2*s^2 := by
    rw [dist_sq]
    change (s-v 0-v 0)^2+(v 1-(s-v 1))^2=2*s^2
    linarith only [span 0,span 1]
  have small : dist p q ≤ 2 := by linarith only [dist_triangle_right p q (h 0),pr,qr]
  nlinarith only [diag,big,small,dist_nonneg (x:=p) (y:=q)]

theorem noCover (hn : 5 ≤ n) {s : ℝ} (hs : 0<s) (big : 2<s^2)
    (hex : n=6 → s^2<3) (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (hA : (⋃ i,C i) = regularPolygon n) (hB : (⋃ i,g i '' C i) = square s)
    : False := by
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

    have cross (j k : Fin 2) (ne : j ≠ k) (p : P) (hp : p ∈ square s) :
        p ∈ g j '' regularPolygon n ∨ dist p (g k 0) ≤ 1 := by
      obtain ⟨l,hl,hit⟩ := cov p hp
      rcases (show l=j ∨ l=k by omega) with rfl|rfl
      · exact .inl hit
      · exact .inr hl
    rcases cover _ (oppositePoint i) with l|r
    · exact cornerVeto hn hs big cap hex (g 0) (g 1) cover (cross 0 1 (by decide))
        i (flagged 0).1 (flagged 1).1 l
    · exact cornerVeto hn hs big cap hex (g 1) (g 0) (fun z hz => (cover z hz).symm)
        (cross 1 0 (by decide)) i (flagged 1).1 (flagged 0).1 r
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


theorem noOverlappingPair {n : ℕ} (hn : n=3 ∨ 5 ≤ n) {s : ℝ} (hs : 0<s)
    (area : MeasureTheory.volume (regularPolygon n)=MeasureTheory.volume (square s))
    (g : Fin 2 → P ≃ᵢ P) (C : Fin 2 → Set P)
    (src : (⋃ i,C i) = regularPolygon n) (dst : (⋃ i,g i '' C i) = square s) : False := by
  let : NeZero n := ⟨by omega⟩
  rcases hn with rfl|ge
  · exact noPairTriangle hs area g C src dst
  have hex : n=6 → s^2<3 := by
    intro e; subst n; exact squareAreaHex hs area
  exact noCover ge hs (areaLower ge hs area) hex g C src dst

theorem missedPoint {n : ℕ} (hn : n=3 ∨ 5 ≤ n) {s : ℝ} (hs : 0<s)
    (area : MeasureTheory.volume (regularPolygon n) = MeasureTheory.volume (square s))
    (g : Fin 2 → P ≃ᵢ P) : (∃ x ∈ regularPolygon n, ∀ j, g j x ∉ square s) ∨
       (∃ y ∈ square s, ∀ j, (g j).symm y ∉ regularPolygon n) := by
  by_contra fail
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
      refine .inr ⟨y,hy,?_⟩
      intro j ex
      apply miss
      refine mem_iUnion.mpr ⟨j,(g j).symm y,⟨ex,?_⟩,(g j).apply_symm_apply y⟩
      change g j ((g j).symm y) ∈ square s
      simpa using hy

  exact noOverlappingPair hn hs area g C old new

#print axioms noOverlappingPair
#print axioms missedPoint
end
end OMA.Opposite

/-
The stronger two-motion theorem rules out even overlapping covers.
Each motion in a triple must therefore carry a fixed nonempty open
patch. This gives one connected region per motion, independent of any
choice of seeds or unknown cuts.
-/

namespace OMA.MotionFilter
open OMA.S_oeis_a110312 OMA.TwoWitness OMA.Opposite Set Filter Topology
open scoped Classical
noncomputable section

theorem interiorNear {S U : Set P} (a : P ≃ᵢ P) {x : P} (op : IsOpen U)
    (near : x ∈ closure U) (test : ∀ᶠ p in 𝓝 x, p ∈ U → a p ∈ S) :
    (interior S).Nonempty := by
  obtain ⟨V,sub,ov,xv⟩ := mem_nhds_iff.mp test
  obtain ⟨p,hp⟩ := mem_closure_iff.mp near V ov xv
  refine ⟨a p,?_⟩
  have openImage : IsOpen (a '' (V ∩ U)) := a.toHomeomorph.isOpenMap _ (ov.inter op)
  apply interior_maximal _ openImage (show a p ∈ a '' (V ∩ U) from ⟨p,hp,rfl⟩)
  rintro _ ⟨q,hq,rfl⟩
  exact sub hq.1 hq.2

def forcedPatch (A B : Set P) (g : Fin 3 → P ≃ᵢ P) (i : Fin 3) :=
    interior (required A B g (initial A B g) i)

variable {n : ℕ} {s : ℝ} {g : Fin 3 → P ≃ᵢ P} {A B : Set P} {z : P}

theorem patchNonempty (hn : n=3 ∨ 5 ≤ n) (hs : 0<s)
    (area : MeasureTheory.volume (regularPolygon n)=MeasureTheory.volume (square s))
    (ca : regularPolygon n ⊆ closure (interior (regularPolygon n)))
    (cb : square s ⊆ closure (interior (square s)))
    (g : Fin 3 → P ≃ᵢ P) (i : Fin 3) :
    (forcedPatch (regularPolygon n) (square s) g i).Nonempty := by
  let f : Fin 2 → Fin 3 := i.succAbove
  have rest (j : Fin 3) (ji : j≠i) : ∃ k, f k=j :=
    (by decide : ∀ t j : Fin 3, j≠t → ∃ k, t.succAbove k=j) i j ji
  rcases missedPoint hn hs area (g ∘ f) with ⟨x,hx,no⟩|⟨y,hy,no⟩
  · have away : ∀ᶠ p in 𝓝 x, ∀ j, g (f j) p ∉ square s := by
      apply Filter.eventually_all.mpr; intro j
      exact ((g (f j)).continuous.tendsto x).eventually ((target_closed s).isOpen_compl.mem_nhds (no j))
    apply interiorNear (IsometryEquiv.refl P) isOpen_interior (ca hx)
    filter_upwards [away] with p hp
    intro mem
    refine .inl ⟨interior_subset mem,?_⟩
    intro j ji hit
    obtain ⟨k,rfl⟩ := rest j ji
    exact hp k hit.2
  · have away : ∀ᶠ p in 𝓝 y, ∀ j, (g (f j)).symm p ∉ regularPolygon n := by
      apply Filter.eventually_all.mpr; intro j
      exact ((g (f j)).symm.continuous.tendsto y).eventually ((poly_closed n).isOpen_compl.mem_nhds (no j))
    apply interiorNear (g i).symm isOpen_interior (cb hy)
    filter_upwards [away] with p hp
    intro mem
    apply Or.inr
    rw [(g i).apply_symm_apply]
    refine ⟨interior_subset mem,?_⟩
    rintro j ji ⟨v,hv,rfl⟩
    obtain ⟨k,rfl⟩ := rest j ji
    apply hp k
    rw [(g (f k)).symm_apply_apply]
    exact hv.1

theorem Layout.commonPatch {C : Fin 3 → Set P} (L : Layout A B g C) (out : z ∉ A)
    (i : Fin 3) : forcedPatch A B g i ⊆ interior (C i) :=
  interior_mono ((forcedCore (z:=z)).trans (L.coreSubset out L.inInitial i))

theorem uniqueOption {i : Fin 3} (ne : (forcedPatch A B g i).Nonempty)
    {T V : Set P} (t : optionFor A B g z (pool A B g z) i T)
    (v : optionFor A B g z (pool A B g z) i V) : T=V := by
  have inc : forcedPatch A B g i ⊆ core A B g z (pool A B g z) i :=
    interior_subset.trans (forcedCore.trans (coreAnti (poolBound A B g z) i))
  have allU (p) (hp : p ∈ forcedPatch A B g i) :
      anchors A B g z (pool A B g z) i p p := .inl ⟨rfl,inc hp⟩
  have op : IsOpen (forcedPatch A B g i) := isOpen_interior
  obtain ⟨p,hp⟩ := ne
  have pt := (t.2 _ _ (allU p hp)).elim id id
  obtain ⟨q,hq,tq⟩ := mem_closure_iff.mp pt _ op hp
  have qv := (v.2 _ _ (allU q hq)).elim id id
  obtain ⟨r,tr,vr⟩ := mem_closure_iff.mp qv T (viable.openSet t isOpen_interior) tq
  exact sameComponent t v tr vr

def singlePool (A B : Set P) (g : Fin 3 → P ≃ᵢ P) (z : P) :=
    let R := pool A B g z
    passesPool A B g z ∧ ∀ i, (forcedPatch A B g i).Nonempty ∧
      IsConnected (allowed A B g z R i) ∧ R i=closure (allowed A B g z R i)

theorem oneChoice (hn : n=3 ∨ 5 ≤ n) (hs : 0<s)
    {C : Fin 3 → Set P} (L : Layout (regularPolygon n) (square s) g C)
    (out : z ∉ regularPolygon n) :
    let A := regularPolygon n
    let B := square s
    let R := pool A B g z
    singlePool A B g z ∧
    ∀ D, Layout A B g D → ∀ i, forcedPatch A B g i ⊆ interior (D i) ∧
      interior (D i) ⊆ allowed A B g z R i ∧ D i ⊆ R i := by
  intro A B R
  have ca := poly_closed n
  have cb := target_closed s
  have ra := usualClosure (fun i => (L.poly i).2.1) L.src
  have rb := usualClosure (C:=moved g C) (fun i => moveRegular (g i) (L.poly i)) L.dst
  have d : DissectsInto A B 3 := ⟨C,g,L.poly,L.src,L.pre,L.dst,L.post⟩
  have area := dissectionVolume d
  obtain ⟨pass,_,t,list,_⟩ := eightChoices hn hs L out
  refine ⟨⟨pass,?_⟩,fun _ l i => ⟨l.commonPatch out i,l.allowedInterior out
    (poolClosed ca cb g z) (l.inPool out) i,l.inPool out i⟩⟩
  intro i
  have ne := patchNonempty hn hs area ra rb g i
  obtain ⟨valid,_,eq⟩ := list i
  rw [←uniqueOption ne (valid 0) (valid 1),union_self] at eq
  let U := allowed A B g z R i
  obtain ⟨x,hx,e⟩ := (valid 0).1
  change t i 0 = connectedComponentIn U x at e
  rw [e] at eq
  have same : U=connectedComponentIn U x := by
    refine Set.Subset.antisymm ?_ (connectedComponentIn_subset _ _)
    intro p hp
    have inc : p ∈ R i := (interior_subset hp).1
    have near : p ∈ closure (connectedComponentIn U x) := eq.le inc
    have op : IsOpen (connectedComponentIn U p) := IsOpen.connectedComponentIn isOpen_interior
    obtain ⟨q,qp,qx⟩ := mem_closure_iff.mp near _ op (mem_connectedComponentIn hp)
    rw [connectedComponentIn_eq qx,←connectedComponentIn_eq qp]
    exact mem_connectedComponentIn hp
  refine ⟨ne,?_,?_⟩
  · change IsConnected U
    rw [same]; exact isConnected_connectedComponentIn_iff.mpr hx
  · change R i=closure U
    exact eq.trans (congrArg closure same.symm)

#print axioms oneChoice
end
end OMA.MotionFilter
