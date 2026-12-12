import TwoWitness

/-
The opposite face of a regular polygon supplies both a point on the
opposite radius and an exact supporting inequality. Its distance from
the centre equals one only when the number of sides is even.
-/
namespace OMA.Opposite
open OMA.S_oeis_a110312 OMA.TwoWitness Real Set Filter Topology
open scoped Classical
noncomputable section
variable {n : ℕ} [NeZero n]

def depth (n : ℕ) := -Real.cos (2*π*↑(n/2 : ℕ)/n)

theorem depthInfo (hn : 5 ≤ n) : 0 < depth n ∧ depth n ≤ 1 ∧ (depth n=1 → n=2*(n/2)) := by
  let t := 2*π*↑(n/2 : ℕ)/n
  have pn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have up : t ≤ π := by
    apply (div_le_iff₀ pn).mpr
    have e : 2*↑(n/2:ℕ) ≤ (n:ℝ) := by exact_mod_cast (show 2*(n/2)≤n by omega)
    linarith only [mul_le_mul_of_nonneg_left e Real.pi_pos.le]
  have low : π/2<t := by
    apply (lt_div_iff₀ pn).mpr
    have e : (n:ℝ) < 4*↑(n/2:ℕ) := by exact_mod_cast (show n<4*(n/2) by omega)
    linarith only [mul_lt_mul_of_pos_left e Real.pi_pos]
  have neg := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) up low
  rw [Real.cos_pi_div_two] at neg
  refine ⟨neg_pos.mpr neg,neg_le.mpr (Real.neg_one_le_cos t),?_⟩
  intro eq; by_contra fail
  have less : t < π := by
    apply (div_lt_iff₀ pn).mpr
    have e : 2*↑(n/2:ℕ) < (n:ℝ) := by exact_mod_cast (show 2*(n/2)<n by omega)
    linarith only [mul_lt_mul_of_pos_left e Real.pi_pos]
  have strict := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith [Real.pi_pos]) le_rfl less
  rw [Real.cos_pi] at strict
  change -Real.cos t=1 at eq
  linarith

theorem rotateBy (i : ZMod n) (d : ℕ) (hd : d≤n) :
    let x := vertex n i.val
    let y := vertex n (i+(d:ZMod n)).val
    let t := 2*π*d/n
    y 0 = Real.cos t*x 0-Real.sin t*x 1 ∧ y 1 = Real.sin t*x 0+Real.cos t*x 1 := by
  let a := 2*π*i.val/n
  let b := 2*π*(i+(d:ZMod n)).val/n
  let t := 2*π*d/n
  have pn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have inc : b = a+t ∨ b=a+t-2*π := by
    have hh : (i+(d:ZMod n)).val = (i.val+d)%n := by
      rw [ZMod.val_add,ZMod.val_natCast,Nat.add_mod_mod]
    rcases lt_or_ge (i.val+d) n with lt|le
    · left; unfold b a t; rw [hh,Nat.mod_eq_of_lt lt,Nat.cast_add]; ring
    · right; unfold b a t
      rw [hh,Nat.mod_eq_sub_mod le,Nat.mod_eq_of_lt (by have := ZMod.val_lt i; omega)]
      rw [Nat.cast_sub le,Nat.cast_add]
      field_simp
  change Real.cos b = Real.cos t*Real.cos a-Real.sin t*Real.sin a ∧
    Real.sin b = Real.sin t*Real.cos a+Real.cos t*Real.sin a
  rcases inc with e|e
  · rw [e,Real.cos_add,Real.sin_add]; constructor <;> ring
  · rw [e,Real.cos_sub_two_pi,Real.sin_sub_two_pi,Real.cos_add,Real.sin_add]; constructor <;> ring

theorem oppositePoint (i : ZMod n) :
    (-depth n) • vertex n i.val ∈ regularPolygon n := by
  let d := n/2
  have hd : d≤n := by omega
  have e := rotateBy i d hd
  have f := rotateBy i (n-d) (by omega)
  dsimp only at e f
  have pn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have diff : 2*π*↑(n-d)/n = -(2*π*↑d/n)+2*π := by
    rw [Nat.cast_sub hd]; field_simp; ring
  rw [diff,Real.cos_add_two_pi,Real.sin_add_two_pi,Real.cos_neg,Real.sin_neg] at f
  have eq : (-depth n) • vertex n i.val =
      (1/2:ℝ) • vertex n (i+(d:ZMod n)).val + (1/2:ℝ) • vertex n (i+((n-d:ℕ):ZMod n)).val := by
    ext a
    change -(-Real.cos (2*π*↑d/n))*vertex n i.val a =
      1/2*vertex n (i+(d:ZMod n)).val a+1/2*vertex n (i+((n-d:ℕ):ZMod n)).val a
    rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
    · exact by linarith only [e.1,f.1]
    · exact by linarith only [e.2,f.2]
  rw [eq]
  exact convex_convexHull ℝ _ (regMem _) (regMem _) (by norm_num) (by norm_num) (by norm_num)

theorem chordUpper (i j : ZMod n) :
    dist (vertex n i.val) (vertex n j.val)^2 ≤ 2+2*depth n := by
  let d := (i-j).val
  have hd : d < n := ZMod.val_lt _
  have shift : j+(d:ZMod n)=i := by simp [d]
  have e := cyclicChord j d hd.le
  rw [shift] at e
  have pn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have low (m : ℕ) (hm : m≤n/2) :
      Real.cos (2*π*↑(n/2:ℕ)/n) ≤ Real.cos (2*π*m/n) := by
    apply Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
    · apply (div_le_iff₀ pn).mpr
      have h : 2*↑(n/2:ℕ) ≤ (n:ℝ) := by exact_mod_cast (show 2*(n/2)≤n by omega)
      linarith only [mul_le_mul_of_nonneg_left h Real.pi_pos.le]
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hm) (by positivity)) pn.le
  rw [e]; unfold depth
  by_cases h : d≤n/2
  · linarith only [low d h]
  · have l := low (n-d) (by omega)
    rw [show 2*π*↑(n-d)/n = -(2*π*↑d/n)+2*π by
      rw [Nat.cast_sub hd.le]; field_simp; ring,Real.cos_add_two_pi,Real.cos_neg] at l
    linarith only [l]

theorem faceBound (i : ZMod n) {p : P} (hp : p ∈ regularPolygon n) :
    dist p (vertex n i.val)^2 ≤ dist p 0^2+1+2*depth n := by
  let S := {x : P | dist x (vertex n i.val)^2 ≤ dist x 0^2+1+2*depth n}
  have conv : Convex ℝ S := by
    intro x hx y hy a b ha hb eq
    unfold S at *
    simp only [mem_ofPred_eq,dist_sq,PiLp.zero_apply,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul] at hx hy ⊢
    let v := vertex n i.val
    have co (j : Fin 2) := congrArg (fun r : ℝ => r*(v j)^2) eq
    linarith only [mul_le_mul_of_nonneg_left hx ha,mul_le_mul_of_nonneg_left hy hb,
      co 0,co 1,eq,congrArg (fun r : ℝ => r*depth n) eq]
  have sub : regularPolygon n ⊆ S := by
    apply convexHull_min _ conv
    rintro _ ⟨j,rfl⟩
    change dist (vertex n j.val) (vertex n i.val)^2 ≤ dist (vertex n j.val) 0^2+1+2*depth n
    have h := chordUpper (j.val:ZMod n) i
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt] at h
    rw [vertex_dist]
    linarith only [h]
  exact sub hp

#print axioms faceBound
#print axioms oppositePoint
end
end OMA.Opposite
