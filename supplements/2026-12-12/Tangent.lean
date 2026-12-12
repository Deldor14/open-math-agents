import TwoWitness

/-
If a corner is covered by only one polygon and is a vertex of that
polygon, any adjacent vertex mapped into the square must lie on an
incident side of the square.
-/

namespace OMA.Opposite
open OMA.S_oeis_a110312 OMA.TwoWitness Real Set Filter Topology
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

theorem minEdge (i j : ZMod n) (ne : j ≠ i) :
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

def delta (a b c x : P) :=
    (x 0-a 0)*(a 0+b 0-2*c 0)+(x 1-a 1)*(a 1+b 1-2*c 1)

theorem edgeSupport (g : P ≃ᵢ P) (i j : ZMod n)
    (adj : dist (vertex n i.val) (vertex n j.val)^2=2-2*Real.cos (2*π/n))
    (p : P) (hp : p ∈ g '' regularPolygon n) :
    delta (g (vertex n i.val)) (g (vertex n j.val)) (g 0) p ≤ 0 := by
  let a := g (vertex n i.val)
  let b := g (vertex n j.val)
  let c := g 0
  let S := {x : P | delta a b c x ≤ 0}
  have conv : Convex ℝ S := by
    intro x hx y hy d e hd he eq
    change delta a b c x ≤ 0 at hx
    change delta a b c y ≤ 0 at hy
    change delta a b c (d • x+e • y) ≤ 0
    have line : delta a b c (d • x+e • y) = d*delta a b c x+e*delta a b c y := by
      unfold delta
      simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
      linarith only [congrArg (fun r : ℝ => r*(a 0*(a 0+b 0-2*c 0)+a 1*(a 1+b 1-2*c 1))) eq]
    rw [line]; exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hd hx) (mul_nonpos_of_nonneg_of_nonpos he hy)
  have sub : g '' regularPolygon n ⊆ S := by
    let f := g.toRealAffineIsometryEquiv.toAffineEquiv.toAffineMap
    change f '' convexHull ℝ (range fun j : Fin n => vertex n j.val) ⊆ S
    rw [f.image_convexHull]
    apply convexHull_min _ conv
    rintro _ ⟨_,⟨k,rfl⟩,rfl⟩
    let l := (k.val:ZMod n)
    have eq : vertex n k.val=vertex n l.val := by
      unfold l; rw [ZMod.val_natCast,Nat.mod_eq_of_lt k.isLt]
    change delta a b c (g (vertex n k.val)) ≤ 0
    rw [eq]
    by_cases same : l=i
    · rw [same]; simp [delta,a]
    have chord := minEdge i l same
    have lengths : dist a b ^ 2 ≤ dist a (g (vertex n l.val)) ^ 2 := by
      unfold a b; rw [g.dist_eq,g.dist_eq,adj]; exact chord
    have onA : dist a c ^ 2 = 1 := by unfold a c; rw [g.dist_eq,vertex_dist]; norm_num
    have onL : dist (g (vertex n l.val)) c ^ 2 = 1 := by unfold c; rw [g.dist_eq,vertex_dist]; norm_num
    have extra := sq_nonneg (dist b (g (vertex n l.val)))
    rw [dist_sq,dist_sq] at lengths
    rw [dist_sq] at onA onL extra
    unfold delta
    linarith only [lengths,onA,onL,extra]
  exact sub hp

theorem deltaBound {s : ℝ} (g : P ≃ᵢ P) (i j : ZMod n)
    (adj : dist (vertex n i.val) (vertex n j.val)^2=2-2*Real.cos (2*π/n))
    (inside : g (vertex n i.val) ∈ square s)
    (near : ∀ᶠ p in 𝓝 (g (vertex n i.val)), p ∈ square s → p ∈ g '' regularPolygon n)
    (q : P) (hq : q ∈ square s) :
    delta (g (vertex n i.val)) (g (vertex n j.val)) (g 0) q ≤ 0 := by
  let v := g (vertex n i.val)
  let p (t : ℝ) := (1-t) • v + t • q
  have cont : Continuous p := by unfold p; fun_prop
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), p t ∈ square s → p t ∈ g '' regularPolygon n := by
    have e : ∀ᶠ u in 𝓝 (p 0), u ∈ square s → u ∈ g '' regularPolygon n := by
      simpa [p,v] using near
    exact cont.continuousWithinAt.eventually e
  have pos : ∀ᶠ t in 𝓝[>] (0:ℝ), 0<t := self_mem_nhdsWithin
  have up : ∀ᶠ t in 𝓝[>] (0:ℝ), t<1 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,cond,lo,hi⟩ := (small.and (pos.and up)).exists
  have coord (a : Fin 2) : 0 ≤ p t a ∧ p t a ≤ s := by
    have lim : 0 ≤ v a ∧ v a ≤ s ∧ 0 ≤ q a ∧ q a ≤ s := by
      unfold v; fin_cases a
      · exact ⟨inside.1,inside.2.1,hq.1,hq.2.1⟩
      · exact ⟨inside.2.2.1,inside.2.2.2,hq.2.2⟩
    change 0 ≤ (1-t)*v a+t*q a ∧ (1-t)*v a+t*q a ≤ s
    obtain ⟨a1,a2,a3,a4⟩ := lim
    exact ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr hi.le) a1) (mul_nonneg lo.le a3),
      by linarith only [mul_le_mul_of_nonneg_left a2 (sub_nonneg.mpr hi.le),mul_le_mul_of_nonneg_left a4 lo.le]⟩
  have bound := edgeSupport g i j adj (p t) (cond ⟨(coord 0).1,(coord 0).2,coord 1⟩)
  have line : delta v (g (vertex n j.val)) (g 0) (p t) = t*delta v (g (vertex n j.val)) (g 0) q := by
    unfold p delta
    simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]; ring
  change delta v (g (vertex n j.val)) (g 0) (p t) ≤ 0 at bound
  rw [line] at bound; exact nonpos_of_mul_nonpos_right bound lo

theorem edgeTrace {s : ℝ} (g : P ≃ᵢ P) (i j : ZMod n)
    (adj : dist (vertex n i.val) (vertex n j.val)^2=2-2*Real.cos (2*π/n))
    (a : g (vertex n i.val) ∈ square s) (b : g (vertex n j.val) ∈ square s)
    (near : ∀ᶠ p in 𝓝 (g (vertex n i.val)), p ∈ square s → p ∈ g '' regularPolygon n)
    (k : Fin 2) :
    (g (vertex n j.val) k-g (vertex n i.val) k)*
      (g (vertex n j.val) k-g (vertex n i.val) k-2*(g 0 k-g (vertex n i.val) k))=0 := by
  let v := g (vertex n i.val)
  let w := g (vertex n j.val)
  let c := g 0
  have left := deltaBound g i j adj a near (!₂[w 0,v 1]) ⟨b.1,b.2.1,a.2.2⟩
  have right := deltaBound g i j adj a near (!₂[v 0,w 1]) ⟨a.1,a.2.1,b.2.2⟩
  change (w 0-v 0)*(v 0+w 0-2*c 0)+(v 1-v 1)*(v 1+w 1-2*c 1) ≤ 0 at left
  change (v 0-v 0)*(v 0+w 0-2*c 0)+(w 1-v 1)*(v 1+w 1-2*c 1) ≤ 0 at right
  have r : (v 0-c 0)^2+(v 1-c 1)^2=1 := regRadius g i
  have t : (w 0-c 0)^2+(w 1-c 1)^2=1 := regRadius g j
  change (w k-v k)*(w k-v k-2*(c k-v k))=0
  rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;> linarith only [left,right,r,t]

#print axioms edgeTrace
end
end OMA.Opposite
