import Rectangle
namespace OMA.Rectangle
open OMA.S_oeis_a110312 Set Real Filter Topology MeasureTheory
open scoped ENNReal Classical
noncomputable section
variable {n : ℕ} [NeZero n]

namespace HexExample

def c : ℝ := Real.sqrt 3/2

theorem cpos : 0<c := by unfold c; positivity

theorem vertices (i : Fin 6) :
    vertex 6 i.val =
      (![!₂[1,0],!₂[1/2,c],!₂[-1/2,c],!₂[-1,0],!₂[-1/2,-c],!₂[1/2,-c]] : Fin 6 → P) i := by
  unfold vertex
  rw [show 2*π*i.val/↑(6:ℕ) = π*i.val/3 by push_cast; ring]
  fin_cases i
  · norm_num
  · norm_num [c,Real.cos_pi_div_three,Real.sin_pi_div_three]
  · rw [show π*↑((⟨2,by decide⟩:Fin 6).val)/3 = π-π/3 by norm_num; ring,
      Real.sin_pi_sub,Real.cos_pi_sub,Real.cos_pi_div_three,Real.sin_pi_div_three]
    norm_num [c,neg_div]
  · rw [show π*↑((⟨3,by decide⟩:Fin 6).val)/3 = π by norm_num]
    norm_num
  · rw [show π*↑((⟨4,by decide⟩:Fin 6).val)/3 = π/3+π by norm_num; ring,
      Real.sin_add_pi,Real.cos_add_pi,Real.cos_pi_div_three,Real.sin_pi_div_three]
    norm_num [c,neg_div]
  · rw [show π*↑((⟨5,by decide⟩:Fin 6).val)/3 = -(π/3)+2*π by norm_num; ring,
      Real.sin_add_two_pi,Real.cos_add_two_pi,Real.sin_neg,Real.cos_neg,Real.cos_pi_div_three,Real.sin_pi_div_three]
    norm_num [c]

def radius (y : ℝ) := 1 - |y|/(2*c)

theorem radiusBounds {y : ℝ} (hy : |y|≤c) : 1/2 ≤ radius y ∧ radius y ≤ 1 := by
  have pos := cpos
  have u : |y|/(2*c) ≤ 1/2 := by rw [div_le_iff₀ (by positivity : 0<2*c)]; linarith
  have l : 0 ≤ |y|/(2*c) := by positivity
  unfold radius
  constructor <;> linarith

theorem shape (p : P) :
    p ∈ regularPolygon 6 ↔ |p 1|≤c ∧ |p 0| ≤ radius (p 1) := by
  have pos := cpos
  constructor
  · have hull : Convex ℝ {z : P | |z 1|≤c ∧ |z 0| ≤ radius (z 1)} := by
      intro x hx y hy a b ha hb eq
      obtain ⟨x1,x2⟩ := hx
      obtain ⟨y1,y2⟩ := hy
      have le (i : Fin 2) : |(a • x + b • y) i| ≤ a*|x i|+b*|y i| := by
        change |a*x i+b*y i| ≤ _
        simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x i) (b*y i)
      constructor
      · linarith only [le 1,congrArg (fun r : ℝ => r*c) eq,mul_le_mul_of_nonneg_left x1 ha,
          mul_le_mul_of_nonneg_left y1 hb]
      · unfold radius at x2 y2 ⊢
        have u := div_le_div_of_nonneg_right (le 1) (by positivity : 0≤2*c)
        rw [add_div,mul_div_assoc,mul_div_assoc] at u
        linarith only [le 0,u,eq,mul_le_mul_of_nonneg_left x2 ha,mul_le_mul_of_nonneg_left y2 hb]
    intro hp; apply convexHull_min _ hull hp
    rintro _ ⟨i,rfl⟩
    dsimp only; rw [vertices]
    have rr : radius c = 1/2 := by
      unfold radius; rw [abs_of_pos pos]; field_simp; ring
    have rr' : radius (-c) = 1/2 := by simpa [radius] using rr
    have r0 : radius 0 = 1 := by simp [radius]
    fin_cases i <;> norm_num [abs_of_pos pos,rr,rr',r0] <;> linarith
  · rintro ⟨hy,hx⟩
    have mem (i : Fin 6) := vertices i ▸
      (show vertex 6 i.val ∈ regularPolygon 6 from subset_convexHull ℝ _ ⟨i,rfl⟩)
    have conv : Convex ℝ (regularPolygon 6) := convex_convexHull _ _
    let a := |p 1|/c
    have ha : 0≤a := by unfold a; positivity
    have hb : 0 ≤ 1-a := sub_nonneg.mpr (by unfold a; rw [div_le_iff₀ pos]; simpa using hy)
    have ends (x : ℝ) (base : (!₂[x,0] : P) ∈ regularPolygon 6)
        (up : (!₂[x/2,c] : P) ∈ regularPolygon 6)
        (lo : (!₂[x/2,-c] : P) ∈ regularPolygon 6) :
        (!₂[x * radius (p 1),p 1] : P) ∈ regularPolygon 6 := by
      have coord : x * radius (p 1) = (1-a)*x + a*(x/2) := by unfold a radius; ring
      rcases le_total 0 (p 1) with l|l
      · have eq : (!₂[x * radius (p 1),p 1] : P) = (1-a) • (!₂[x,0]:P) + a • (!₂[x/2,c]:P) := by
          ext i; fin_cases i
          · change x * radius (p 1)=(1-a)*x+a*(x/2); exact coord
          · change p 1=(1-a)*0+a*c; unfold a; rw [abs_of_nonneg l]; field_simp; ring
        rw [eq]; exact conv base up hb ha (by ring)
      · have eq : (!₂[x * radius (p 1),p 1] : P) = (1-a) • (!₂[x,0]:P) + a • (!₂[x/2,-c]:P) := by
          ext i; fin_cases i
          · change x * radius (p 1)=(1-a)*x+a*(x/2); exact coord
          · change p 1=(1-a)*0+a*(-c); unfold a; rw [abs_of_nonpos l]; field_simp; ring
        rw [eq]; exact conv base lo hb ha (by ring)
    have left := ends (-1) (mem 3) (mem 2) (mem 4)
    have right := ends 1 (mem 0) (mem 1) (mem 5)
    let r := radius (p 1)
    have hr : 0<r := by unfold r; linarith [(radiusBounds hy).1]
    let b := (p 0+r)/(2*r)
    obtain ⟨l,u⟩ := abs_le.mp hx
    have b0 : 0≤b := div_nonneg (by unfold r; linarith) (by positivity)
    have b1 : 0≤1-b := by
      apply sub_nonneg.mpr; unfold b; rw [div_le_iff₀ (by positivity : 0<2*r)]
      unfold r; linarith
    have eq : p = (1-b) • (!₂[-1*r,p 1] : P) + b • (!₂[1*r,p 1]:P) := by
      ext i; fin_cases i
      · change p 0=(1-b)*(-1*r)+b*(1*r); unfold b; field_simp; ring
      · change p 1=(1-b)*p 1+b*p 1; ring
    exact eq.symm ▸ conv left right b1 b0 (by ring)

end HexExample
namespace HexExample

def s : Fin 2 → ℝ := ![3/2,2*c]
def move (a : ℝ) : P ≃ᵢ P := IsometryEquiv.addRight (!₂[a,c] : P)
def first : Set P := {p | p ∈ regularPolygon 6 ∧ -1/2 ≤ p 0 ∧
  (¬Irrational (p 1) ∨ 1/2 < p 0 ∨ p 0 < 1/2-radius (p 1))}
def second : Set P := {p | p ∈ regularPolygon 6 ∧ p 0 ≤ 1/2 ∧
  (Irrational (p 1) ∨ p 0 < -1/2 ∨ radius (p 1)-1/2 < p 0)}

theorem before : first ∪ second = regularPolygon 6 := by
  ext p
  constructor
  · rintro (h|h) <;> exact h.1
  · intro h
    by_cases q : Irrational (p 1)
    · by_cases lo : p 0 ≤ 1/2
      · exact .inr ⟨h,lo,.inl q⟩
      · exact .inl ⟨h,by linarith,.inr (.inl (lt_of_not_ge lo))⟩
    · by_cases hi : -1/2 ≤ p 0
      · exact .inl ⟨h,hi,.inl q⟩
      · exact .inr ⟨h,by linarith,.inr (.inl (lt_of_not_ge hi))⟩

theorem reach (a : ℝ) (C : Set P) (p : P) :
    p ∈ move a '' C ↔ (!₂[p 0-a,p 1-c]:P) ∈ C := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    have e : (!₂[move a z 0-a,move a z 1-c]:P)=z := by
      ext i; fin_cases i
      · change z 0+a-a=z 0; ring
      · change z 1+c-c=z 1; ring
    rwa [e]
  · intro h
    refine ⟨_,h,?_⟩
    ext i; fin_cases i
    · change p 0-a+a=p 0; ring
    · change p 1-c+c=p 1; ring

theorem after : move (1/2) '' first ∪ move 1 '' second = box s := by
  ext p
  rw [mem_union,reach,reach]
  change (((!₂[p 0-1/2,p 1-c]:P) ∈ regularPolygon 6 ∧ -1/2 ≤ p 0-1/2 ∧
    (¬Irrational (p 1-c) ∨ 1/2 < p 0-1/2 ∨ p 0-1/2 < 1/2-radius (p 1-c))) ∨
    ((!₂[p 0-1,p 1-c]:P) ∈ regularPolygon 6 ∧ p 0-1 ≤ 1/2 ∧
    (Irrational (p 1-c) ∨ p 0-1 < -1/2 ∨ radius (p 1-c)-1/2 < p 0-1))) ↔
    0 ≤ p 0 ∧ p 0 ≤ 3/2 ∧ 0 ≤ p 1 ∧ p 1 ≤ 2*c
  rw [shape,shape]
  change (((|p 1-c|≤c ∧ |p 0-1/2|≤radius (p 1-c)) ∧ -1/2 ≤ p 0-1/2 ∧
    (¬Irrational (p 1-c) ∨ 1/2 < p 0-1/2 ∨ p 0-1/2 < 1/2-radius (p 1-c))) ∨
    ((|p 1-c|≤c ∧ |p 0-1|≤radius (p 1-c)) ∧ p 0-1 ≤ 1/2 ∧
    (Irrational (p 1-c) ∨ p 0-1 < -1/2 ∨ radius (p 1-c)-1/2 < p 0-1))) ↔ _
  constructor
  · rintro (⟨⟨hy,hx⟩,lo,_⟩|⟨⟨hy,hx⟩,lo,_⟩) <;>
      have cap := (radiusBounds hy).2 <;> rw [abs_le] at hy hx <;>
      exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨xl,xr,yl,yr⟩
    have hy : |p 1-c|≤c := abs_le.mpr ⟨by linarith,by linarith⟩
    have cap := (radiusBounds hy).1
    by_cases q : Irrational (p 1-c)
    · by_cases hi : -radius (p 1-c) ≤ p 0-1
      · exact .inr ⟨⟨hy,abs_le.mpr ⟨hi,by linarith⟩⟩,by linarith,.inl q⟩
      · exact .inl ⟨⟨hy,abs_le.mpr ⟨by linarith,by linarith⟩⟩,by linarith,.inr (.inr (by linarith))⟩
    · by_cases lo : p 0-1/2 ≤ radius (p 1-c)
      · exact .inl ⟨⟨hy,abs_le.mpr ⟨by linarith,lo⟩⟩,by linarith,.inl q⟩
      · exact .inr ⟨⟨hy,abs_le.mpr ⟨by linarith,by linarith⟩⟩,by linarith,.inr (.inr (by linarith))⟩

/-- At every first coordinate, the possible overlap excludes either
all rational or all irrational values of the translated second coordinate. -/
theorem oscillate (A B : Set P) (a : ℝ)
    (apart : ∀ p ∈ A ∩ B, ∀ q ∈ A ∩ B, p 0 = q 0 →
      ¬Irrational (p 1-a) → Irrational (q 1-a) → False) :
    Disjoint (interior A) (interior B) := by
  apply Set.disjoint_left.mpr
  intro p h k
  let f (z : ℝ) : P := !₂[p 0,z+a]
  have cont : Continuous f := by unfold f; fun_prop
  have eq : f (p 1-a) = p := by
    ext i; fin_cases i
    · rfl
    · change p 1-a+a=p 1; ring
  have op : f ⁻¹' (A ∩ B) ∈ 𝓝 (p 1-a) := by
    apply cont.continuousAt
    rw [eq]
    exact inter_mem (mem_interior_iff_mem_nhds.mp h) (mem_interior_iff_mem_nhds.mp k)
  obtain ⟨l,r,⟨hl,hr⟩,mem⟩ := mem_nhds_iff_exists_Ioo_subset.mp op
  obtain ⟨x,lx,rx⟩ := exists_rat_btwn (hl.trans hr)
  obtain ⟨y,iy,ly,ry⟩ := exists_irrational_btwn (hl.trans hr)
  apply apart (f x) (mem ⟨lx,rx⟩) (f y) (mem ⟨ly,ry⟩) rfl
  · change ¬Irrational ((x:ℝ)+a-a)
    rw [add_sub_cancel_right]
    exact fun e => e ⟨x,rfl⟩
  · change Irrational (y+a-a)
    rwa [add_sub_cancel_right]

theorem pre : Disjoint (interior first) (interior second) := by
  apply oscillate _ _ 0
  rintro p ⟨⟨hp,lp,_⟩,⟨_,_,cp⟩⟩ q ⟨⟨hq,_,cq⟩,⟨_,rq,_⟩⟩ e np iq
  rw [sub_zero] at np iq
  have rp := (radiusBounds ((shape p).mp hp).1).1
  have rr := (radiusBounds ((shape q).mp hq).1).1
  rcases cp.resolve_left np with l|l
  · linarith
  rcases cq.resolve_left (not_not.mpr iq) with k|k <;> linarith

theorem post : Disjoint (interior (move (1/2) '' first)) (interior (move 1 '' second)) := by
  apply oscillate _ _ c
  rintro p ⟨pa,pb⟩ q ⟨qa,qb⟩ e np iq
  obtain ⟨ph,_,_⟩ := (reach _ _ _).mp pa
  obtain ⟨_,_,pc⟩ := (reach _ _ _).mp pb
  obtain ⟨_,_,qc⟩ := (reach _ _ _).mp qa
  obtain ⟨qh,_,_⟩ := (reach _ _ _).mp qb
  have pbd := ((shape _).mp ph).2
  have qbd := ((shape _).mp qh).2
  change |p 0-1/2| ≤ radius (p 1-c) at pbd
  change |q 0-1| ≤ radius (q 1-c) at qbd
  change Irrational (p 1-c) ∨ p 0-1 < -1/2 ∨ radius (p 1-c)-1/2 < p 0-1 at pc
  change ¬Irrational (q 1-c) ∨ 1/2 < q 0-1/2 ∨ q 0-1/2 < 1/2-radius (q 1-c) at qc
  rw [abs_le] at pbd qbd
  rcases pc.resolve_left np with l|l
  · rcases qc.resolve_left (not_not.mpr iq) with k|k <;> linarith
  · linarith

end HexExample
namespace HexExample

theorem radiusCont : Continuous radius := by unfold radius; fun_prop

theorem absInt : (∫ x in -c..c, |x|) = c^2 := by
  have pos := cpos
  have below : (∫ x in -c..(0:ℝ), |x|) = ∫ x in -c..(0:ℝ), -x := by
    apply intervalIntegral.integral_congr
    intro x h
    rw [Set.uIcc_of_le (by linarith : -c≤0)] at h
    exact abs_of_nonpos h.2
  have above : (∫ x in (0:ℝ)..c, |x|) = ∫ x in (0:ℝ)..c, x := by
    apply intervalIntegral.integral_congr
    intro x h
    rw [Set.uIcc_of_le pos.le] at h
    exact abs_of_nonneg h.1
  have cont : Continuous (fun x : ℝ => |x|) := continuous_abs
  rw [←intervalIntegral.integral_add_adjacent_intervals (cont.intervalIntegrable (-c) 0)
    (cont.intervalIntegrable 0 c),below,above,intervalIntegral.integral_neg,integral_id,integral_id]
  ring

theorem sectionInt : (∫ y in Icc (-c) c, (2-|y|/c)) = 3*c := by
  have pos := cpos
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by linarith : -c ≤ c),
    intervalIntegral.integral_sub intervalIntegrable_const
      ((show Continuous (fun x : ℝ => |x|/c) by fun_prop).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_div,absInt]
  simp only [smul_eq_mul]
  field_simp; ring

theorem area : volume (regularPolygon 6) = volume (box s) := by
  let R := {p : ℝ × ℝ | p.1 ∈ Icc (-c) c ∧ p.2 ∈ Icc (-radius p.1) (radius p.1)}
  have cr := radiusCont.comp (continuous_fst (X:=ℝ) (Y:=ℝ))
  have meas : MeasurableSet R := by
    exact (measurable_fst measurableSet_Icc).inter
      (((isClosed_le cr.neg continuous_snd).inter (isClosed_le continuous_snd cr)).measurableSet)
  have pre : regularPolygon 6 = axisSwap ⁻¹' (WithLp.ofLp ⁻¹' (MeasurableEquiv.finTwoArrow ⁻¹' R)) := by
    ext p
    rw [shape]
    change _ ↔ p 1 ∈ Icc (-c) c ∧ p 0 ∈ Icc (-radius (p 1)) (radius (p 1))
    simp only [abs_le,mem_Icc]
  have preMeas := MeasurableEquiv.finTwoArrow.measurable meas
  rw [pre,rigidPre,(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage preMeas.nullMeasurableSet,
    (volume_preserving_finTwoArrow ℝ).measure_preimage meas.nullMeasurableSet]
  have pos := cpos
  have target : volume (box s) = ENNReal.ofReal (3*c) := by
    unfold box; rw [volumeRect,sub_zero,sub_zero]
    change ENNReal.ofReal (3/2)*ENNReal.ofReal (2*c)=_
    rw [←ENNReal.ofReal_mul (by norm_num)]; congr 1; ring
  rw [target]
  change ((volume : Measure ℝ).prod volume) R = _
  rw [Measure.prod_apply meas]
  have fibre : (fun y : ℝ => volume (Prod.mk y ⁻¹' R)) =
      (Icc (-c) c).indicator (fun y => ENNReal.ofReal (2-|y|/c)) := by
    funext y
    rw [indicator_apply]
    by_cases h : y ∈ Icc (-c) c
    · have eq : Prod.mk y ⁻¹' R = Icc (-radius y) (radius y) := by
        ext z
        change (y ∈ Icc (-c) c ∧ z ∈ Icc (-radius y) (radius y)) ↔ _
        simp only [h,true_and]
      rw [if_pos h,eq,Real.volume_Icc]
      congr 1; unfold radius; ring
    · have eq : Prod.mk y ⁻¹' R = ∅ := by
        ext z
        change (y ∈ Icc (-c) c ∧ z ∈ Icc (-radius y) (radius y)) ↔ _
        simp only [h,false_and,mem_empty_iff_false]
      rw [if_neg h,eq,measure_empty]
  rw [fibre,lintegral_indicator measurableSet_Icc]
  have it : IntegrableOn (fun y : ℝ => 2-|y|/c) (Icc (-c) c) volume :=
    (show Continuous (fun y : ℝ => 2-|y|/c) by fun_prop).integrableOn_Icc
  have nn : 0 ≤ᵐ[volume.restrict (Icc (-c) c)] (fun y : ℝ => 2-|y|/c) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
    change 0 ≤ 2-|y|/c
    apply sub_nonneg.mpr
    rw [div_le_iff₀ pos]
    linarith only [abs_le.mpr hy,pos]
  rw [←ofReal_integral_eq_lintegral_ofReal it nn,sectionInt]

theorem borel : MeasurableSet first ∧ MeasurableSet second := by
  have a : Continuous (fun p : P => p 0) := by fun_prop
  have b : Continuous (fun p : P => p 1) := by fun_prop
  have r := radiusCont.comp b
  have ir : MeasurableSet {p : P | Irrational (p 1)} :=
    (b.measurable (Set.countable_range ((↑) : ℚ → ℝ)).measurableSet).compl
  have q : MeasurableSet {p : P | ¬ Irrational (p 1)} := ir.compl
  constructor
  · exact (poly_closed 6).measurableSet.inter ((isClosed_le continuous_const a).measurableSet.inter
      (q.union ((isOpen_lt continuous_const a).measurableSet.union
        (isOpen_lt a (continuous_const.sub r)).measurableSet)))
  · exact (poly_closed 6).measurableSet.inter ((isClosed_le a continuous_const).measurableSet.inter
      (ir.union ((isOpen_lt a continuous_const).measurableSet.union
        (isOpen_lt (r.sub continuous_const) a).measurableSet)))

/-- An equal-area hexagon-to-rectangle example with two Borel pieces
whose interiors are disjoint in both arrangements. The pieces themselves
overlap on sets too large for the small-overlap dissection theorem. -/
theorem sharpness :
    (∀ i, 0<s i) ∧ volume (regularPolygon 6)=volume (box s) ∧
    MeasurableSet first ∧ MeasurableSet second ∧ first ∪ second = regularPolygon 6 ∧
    move (1/2) '' first ∪ move 1 '' second = box s ∧
    Disjoint (interior first) (interior second) ∧
    Disjoint (interior (move (1/2) '' first)) (interior (move 1 '' second)) := by
  refine ⟨?_,area,borel.1,borel.2,before,after,pre,post⟩
  intro i; fin_cases i
  · change 0 < (3:ℝ)/2; norm_num
  · change 0 < 2*c; linarith [cpos]

#print axioms sharpness
end HexExample
namespace HexExample

theorem overlapSlice (y : ℝ) :
    volume {x : ℝ | (!₂[x,y] : P) ∈ first ∩ second} =
      (Icc (-c) c).indicator (fun z => ENNReal.ofReal (|z|/(2*c))) y := by
  rw [indicator_apply]
  by_cases h : y ∈ Icc (-c) c
  · rw [if_pos h]
    have hy : |y|≤c := abs_le.mpr h
    obtain ⟨l,r⟩ := radiusBounds hy
    by_cases q : Irrational y
    · have eq : {x : ℝ | (!₂[x,y]:P) ∈ first ∩ second} = Ico (-1/2) (1/2-radius y) := by
        ext x
        constructor
        · rintro ⟨⟨_,lo,alt⟩,⟨_,up,_⟩⟩
          change x ≤ 1/2 at up
          change ¬Irrational y ∨ 1/2 < x ∨ x < 1/2-radius y at alt
          exact ⟨lo,(alt.resolve_left (not_not.mpr q)).resolve_left (not_lt.mpr up)⟩
        · rintro ⟨a,b⟩
          have point : (!₂[x,y]:P) ∈ regularPolygon 6 :=
            (shape _).mpr ⟨hy,show |x| ≤ radius y from abs_le.mpr ⟨by linarith,by linarith⟩⟩
          exact ⟨⟨point,a,.inr (.inr b)⟩,⟨point,show x≤1/2 by linarith,.inl q⟩⟩
      rw [eq,Real.volume_Ico]; congr 1; unfold radius; ring
    · have eq : {x : ℝ | (!₂[x,y]:P) ∈ first ∩ second} = Ioc (radius y-1/2) (1/2) := by
        ext x
        constructor
        · rintro ⟨⟨_,lo,_⟩,⟨_,up,alt⟩⟩
          change -1/2 ≤ x at lo
          change Irrational y ∨ x < -1/2 ∨ radius y-1/2 < x at alt
          exact ⟨(alt.resolve_left q).resolve_left (not_lt.mpr lo),up⟩
        · rintro ⟨a,b⟩
          have point : (!₂[x,y]:P) ∈ regularPolygon 6 :=
            (shape _).mpr ⟨hy,show |x| ≤ radius y from abs_le.mpr ⟨by linarith,by linarith⟩⟩
          exact ⟨⟨point,show -1/2≤x by linarith,.inl q⟩,⟨point,b,.inr (.inr a)⟩⟩
      rw [eq,Real.volume_Ioc]; congr 1; unfold radius; ring
  · have eq : {x : ℝ | (!₂[x,y]:P) ∈ first ∩ second} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      intro x hx
      exact h (abs_le.mp (((shape _).mp hx.1.1).1))
    rw [eq,measure_empty,if_neg h]

theorem overlapBefore : volume (first ∩ second) = ENNReal.ofReal (c/2) := by
  let R := {p : ℝ × ℝ | (!₂[p.2,p.1]:P) ∈ first ∩ second}
  have meas : MeasurableSet R := by
    have cont : Continuous (fun p : ℝ × ℝ => (!₂[p.2,p.1]:P)) := by fun_prop
    exact cont.measurable (borel.1.inter borel.2)
  have pre : first ∩ second = axisSwap ⁻¹' (WithLp.ofLp ⁻¹' (MeasurableEquiv.finTwoArrow ⁻¹' R)) := by
    ext p
    change p ∈ first ∩ second ↔ (!₂[p 0,p 1]:P) ∈ first ∩ second
    rw [show (!₂[p 0,p 1] : P)=p by ext i; fin_cases i <;> rfl]
  have preMeas := MeasurableEquiv.finTwoArrow.measurable meas
  rw [pre,rigidPre,(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage preMeas.nullMeasurableSet,
    (volume_preserving_finTwoArrow ℝ).measure_preimage meas.nullMeasurableSet]
  change ((volume : Measure ℝ).prod volume) R = _
  rw [Measure.prod_apply meas]
  have fibre : (fun y : ℝ => volume (Prod.mk y ⁻¹' R)) =
      (Icc (-c) c).indicator (fun y => ENNReal.ofReal (|y|/(2*c))) := funext overlapSlice
  rw [fibre,lintegral_indicator measurableSet_Icc]
  have it : IntegrableOn (fun y : ℝ => |y|/(2*c)) (Icc (-c) c) volume :=
    (show Continuous (fun y : ℝ => |y|/(2*c)) by fun_prop).integrableOn_Icc
  have pos := cpos
  have nn : 0 ≤ᵐ[volume.restrict (Icc (-c) c)] (fun y : ℝ => |y|/(2*c)) :=
    Filter.Eventually.of_forall (fun y => show 0 ≤ |y|/(2*c) by positivity)
  rw [←ofReal_integral_eq_lintegral_ofReal it nn,integral_Icc_eq_integral_Ioc,
    ←intervalIntegral.integral_of_le (by linarith : -c≤c),intervalIntegral.integral_div,absInt]
  congr 1; field_simp

theorem overlapAfter : volume (move (1/2) '' first ∩ move 1 '' second) = ENNReal.ofReal (c/2) := by
  have base := measure_union_add_inter (μ:=volume) first borel.2
  have moved : MeasurableSet (move 1 '' second) := by
    have inv : move 1 '' second = (move 1).symm ⁻¹' second := by
      ext p; constructor
      · rintro ⟨z,hz,rfl⟩
        change (move 1).symm (move 1 z) ∈ second
        rwa [IsometryEquiv.symm_apply_apply]
      · intro h
        exact ⟨_,h,(move 1).apply_symm_apply p⟩
    rw [inv]; exact (move 1).symm.continuous.measurable borel.2
  have out := measure_union_add_inter (μ:=volume) (move (1/2) '' first) moved
  rw [before,overlapBefore] at base
  rw [after,←area,rigidVolume,rigidVolume] at out
  have finite : volume (regularPolygon 6) ≠ ∞ :=
    ((Set.finite_range _).isCompact_convexHull ℝ).measure_ne_top
  exact (ENNReal.add_right_inj finite).mp (out.trans base.symm)

#print axioms overlapBefore
#print axioms overlapAfter
end HexExample
end
end OMA.Rectangle
