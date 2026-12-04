import Mathlib
import FormalConjectures.OEIS.«253187»

/-! For Sun’s six polygonal order pairs, simultaneous inert-prime congruences exclude every prescribed finite range of third indices on recurring intervals. -/

namespace PolygonalPrimeBarrier

/-- A fixed residue class modulo an inert prime squared contains no sums of two squares. -/
theorem inert_residue {p : ℕ} (hp : p.Prime) (h3 : p%4 = 3) (z x y : ℤ) :
    x^2+y^2 ≠ (p : ℤ)+(p : ℤ)^2*z := by
  intro h
  let : Fact p.Prime := ⟨hp⟩
  have hm := congrArg (Int.castRingHom (ZMod p)) h
  have modsum : (x : ZMod p)^2 + (y : ZMod p)^2 = 0 := by simpa using hm
  have neg : (x : ZMod p)^2 = -(y : ZMod p)^2 := eq_neg_of_add_eq_zero_left modsum
  have hx : (x : ZMod p) = 0 := by
    by_contra hn
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hn neg h3
  have hy : (y : ZMod p) = 0 := by
    by_contra hn
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' hn neg h3
  obtain ⟨a,ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd x p).mp hx
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y p).mp hy
  rw [ha,hb] at h
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have one : (p : ℤ)*(a^2+b^2-z) = 1 := by
    apply mul_left_cancel₀ hp0
    nlinarith only [h]
  have bad : (p : ℤ) ∣ 1 := ⟨_,one.symm⟩
  exact hp.not_dvd_one (by exact_mod_cast bad)


private theorem affine_residue (w : ℕ) (hw : 0 < w) (c : ℤ) :
    ∃ r P : ℕ, 0 < P ∧ ∀ (t : ℕ) (x y : ℤ),
      x^2+y^2 ≠ (w : ℤ)*(r+P*t : ℕ)+c := by
  obtain ⟨p,hpw,hp,h3⟩ := Nat.forall_exists_prime_gt_and_modEq w (q := 4) (a := 3)
    (by decide) (by decide)
  have three : p%4 = 3 := h3
  have hc : w.Coprime (p^2) := (hp.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_of_pos_of_lt hw hpw)).symm.pow_right _
  have hn : NeZero (p^2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let u : ZMod (p^2) := (w : ZMod (p^2))⁻¹ * (p-c)
  have hu : (w : ZMod (p^2))*u + c = p := by
    dsimp [u]
    rw [← mul_assoc, ZMod.coe_mul_inv_eq_one w hc, one_mul]
    ring
  have castEq : ((p : ℤ) : ZMod (p^2)) = (((w : ℤ)*u.val+c : ℤ) : ZMod (p^2)) := by
    push_cast
    simpa only [ZMod.natCast_zmod_val] using hu.symm
  obtain ⟨s,hs⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp castEq
  push_cast at hs
  refine ⟨u.val,p^2,pow_pos hp.pos _,?_⟩
  intro t x y h
  apply inert_residue hp three (s+(w : ℤ)*t) x y
  push_cast at h
  nlinarith only [hs,h]

/-- Every finite list of integer affine shifts with positive integral slopes
simultaneously avoids sums of two integral squares on an infinite progression. -/
theorem finite_affine_barrier (F : List (ℕ × ℤ)) (pos : ∀ a ∈ F, 0 < a.1) :
    ∃ b D : ℕ, 0 < D ∧ ∀ (t : ℕ) (a : ℕ × ℤ), a ∈ F → ∀ x y : ℤ,
      x^2+y^2 ≠ (a.1 : ℤ)*(b+D*t : ℕ)+a.2 := by
  induction F with
  | nil => exact ⟨0,1,by decide,by simp⟩
  | cons a F ih =>
    have ha := pos a (by simp)
    obtain ⟨b,D,hD,old⟩ := ih (fun v hv => pos v (List.mem_cons_of_mem _ hv))
    obtain ⟨r,P,hP,newBarrier⟩ := affine_residue (a.1*D) (Nat.mul_pos ha hD) ((a.1 : ℤ)*b+a.2)
    refine ⟨b+D*r,D*P,Nat.mul_pos hD hP,?_⟩
    intro t v hv x y h
    rcases List.mem_cons.mp hv with rfl | hv
    · apply newBarrier t x y
      push_cast at h ⊢
      linear_combination h
    · apply old (r+P*t) v hv x y
      push_cast at h ⊢
      linear_combination h

#print axioms finite_affine_barrier

#print axioms inert_residue

end PolygonalPrimeBarrier

namespace PolygonalSquareIdentity

private theorem twice_positive (k x : ℕ) (hk : 4 ≤ k) :
    2*(Nat.polygonalNumber k x : ℤ) = ((k : ℤ)-2)*x^2-((k : ℤ)-4)*x := by
  cases x with
  | zero => simp
  | succ u =>
    have hd : 2 ∣ (k-2)*(u+1)*u := by
      rw [mul_assoc, Nat.mul_comm (u+1) u]
      exact dvd_mul_of_dvd_right (Nat.two_dvd_mul_add_one u) _
    have h := Nat.mul_div_cancel' hd
    have z := congrArg (fun n : ℕ => (n : ℤ)) h
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (show 2 ≤ k by omega)] at z
    simp only [Nat.polygonalNumber,Nat.succ_sub_one,Nat.cast_add,Nat.cast_succ]
    linear_combination z

private theorem twice_negative (k y : ℕ) (hk : 4 ≤ k) :
    2*(Nat.generalizedPolygonalNumber k (-(y : ℤ)) : ℤ) =
      ((k : ℤ)-2)*y^2+((k : ℤ)-4)*y := by
  let R : ℤ := ((k : ℤ)-2)*y^2+((k : ℤ)-4)*y
  have Rpos : 0 ≤ R := by
    have k2 : (2 : ℤ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
    have k4 : (4 : ℤ) ≤ k := by exact_mod_cast hk
    exact add_nonneg (mul_nonneg (by omega) (sq_nonneg _)) (mul_nonneg (by omega) (by positivity))
  have hd : (2 : ℤ) ∣ R := by
    obtain ⟨e,he⟩ := (Int.even_mul_succ_self (y : ℤ)).two_dvd
    refine ⟨((k : ℤ)-2)*e-y,?_⟩
    dsimp [R]
    linear_combination ((k : ℤ)-2)*he
  rw [Nat.generalizedPolygonalNumber, if_pos (show 3 ≤ k by omega)]
  rw [show ((k : ℤ)-2)*(-(y : ℤ))^2-((k : ℤ)-4)*(-(y : ℤ)) = R by dsimp [R]; ring]
  rw [Int.toNat_of_nonneg (Int.ediv_nonneg Rpos (by decide)),mul_comm,Int.ediv_mul_cancel hd]

/-- Completing two squares keeps the sign conventions of Sun's formal statement. -/
theorem mixed_identity {k x y s n : ℕ} (hk : 4 ≤ k)
    (eq : Nat.polygonalNumber k x + Nat.generalizedPolygonalNumber k (-(y : ℤ)) + s = n) :
    ∃ U V : ℤ, U^2+V^2 = (4*(k-2) : ℕ)*(n : ℤ) +
      (((k : ℤ)-4)^2 - (4*(k-2) : ℕ)*(s : ℤ)) := by
  refine ⟨((k : ℤ)-2)*(x+y),((k : ℤ)-2)*((x : ℤ)-y)-((k : ℤ)-4),?_⟩
  have hi := congrArg (fun n : ℕ => (n : ℤ)) eq
  push_cast at hi
  push_cast [Nat.cast_sub (show 2 ≤ k by omega)]
  linear_combination -2*((k : ℤ)-2)*(twice_positive k x hk) -
    2*((k : ℤ)-2)*(twice_negative k y hk) + 4*((k : ℤ)-2)*hi

#print axioms mixed_identity

end PolygonalSquareIdentity


namespace PolygonalIndexBarrier

/-- Exclude a finite list of orders and third summands uniformly throughout recurring blocks. -/
theorem recurring_blocks (choices : List (ℕ × ℕ)) (orders : ∀ v ∈ choices, 4 ≤ v.1) (L : ℕ) :
    ∃ b D : ℕ, 0 < D ∧ ∀ t j : ℕ, j ≤ L → ∀ v ∈ choices, ∀ x y : ℕ,
      Nat.polygonalNumber v.1 x + Nat.generalizedPolygonalNumber v.1 (-(y : ℤ)) + v.2 ≠ b+D*t+j := by
  let form (v : ℕ × ℕ) (j : ℕ) : ℕ × ℤ :=
    (4*(v.1-2), ((v.1 : ℤ)-4)^2 - (4*(v.1-2) : ℕ)*(v.2 : ℤ) + (4*(v.1-2) : ℕ)*(j : ℤ))
  let F := choices.flatMap fun v => (List.range (L+1)).map (form v)
  have pos : ∀ a ∈ F, 0 < a.1 := by
    intro a ha
    simp only [F,List.mem_flatMap,List.mem_map] at ha
    obtain ⟨v,hv,j,_,rfl⟩ := ha
    have hv4 := orders v hv
    dsimp [form]
    omega
  obtain ⟨b,D,hD,avoid⟩ := PolygonalPrimeBarrier.finite_affine_barrier F pos
  refine ⟨b,D,hD,?_⟩
  intro t j hj v hv x y eq
  obtain ⟨U,V,h⟩ := PolygonalSquareIdentity.mixed_identity (orders v hv) eq
  have mem : form v j ∈ F := List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩⟩
  apply avoid t (form v j) mem U V
  rw [h]
  dsimp [form]
  ring

/-- All the listed bases and generalized polygonal indices are excluded together,
for every position of the same block in a single infinite arithmetic progression. -/
theorem finite_indices (orders : List (ℕ × ℕ)) (indices : List ℤ)
    (hk : ∀ v ∈ orders, 4 ≤ v.1) (L : ℕ) :
    ∃ b D : ℕ, 0 < D ∧ ∀ t j : ℕ, j ≤ L → ∀ v ∈ orders, ∀ z ∈ indices, ∀ x y : ℕ,
      Nat.polygonalNumber v.1 x + Nat.generalizedPolygonalNumber v.1 (-(y : ℤ)) +
        Nat.generalizedPolygonalNumber v.2 z ≠ b+D*t+j := by
  let choices := orders.flatMap fun v => indices.map fun z => (v.1,Nat.generalizedPolygonalNumber v.2 z)
  have h4 : ∀ a ∈ choices, 4 ≤ a.1 := by
    intro a ha
    simp only [choices,List.mem_flatMap,List.mem_map] at ha
    obtain ⟨v,hv,z,_,rfl⟩ := ha
    exact hk v hv
  obtain ⟨b,D,hD,h⟩ := recurring_blocks choices h4 L
  refine ⟨b,D,hD,?_⟩
  intro t j hj v hv z hz x y
  exact h t j hj _ (List.mem_flatMap.mpr ⟨v,hv,List.mem_map.mpr ⟨z,hz,rfl⟩⟩) x y

#print axioms recurring_blocks
#print axioms finite_indices

end PolygonalIndexBarrier


namespace PolygonalIndexBarrier

/-- On recurring blocks, every representation for any of the six pairs in the
original statement uses a third index whose absolute value exceeds B. -/
theorem sun_unbounded_index (B L : ℕ) :
    ∃ b D : ℕ, 0 < D ∧ ∀ t j : ℕ, j ≤ L → ∀ k m : ℕ, (k,m) ∈ OeisA253187.cPairs →
      ∀ (x y : ℕ) (z : ℤ), Nat.polygonalNumber k x + Nat.generalizedPolygonalNumber k (-(y : ℤ)) +
        Nat.generalizedPolygonalNumber m z = b+D*t+j → B < z.natAbs := by
  let orders : List (ℕ × ℕ) := [(5,7),(5,9),(5,13),(6,5),(6,7),(7,5)]
  have ho : ∀ v ∈ orders, 4 ≤ v.1 := by norm_num [orders,List.forall_mem_cons]
  let indices := (Finset.Icc (-(B : ℤ)) B).toList
  obtain ⟨b,D,hD,h⟩ := finite_indices orders indices ho L
  refine ⟨b,D,hD,?_⟩
  intro t j hj k m hkm x y z hz
  have hm : (k,m) ∈ orders := by simpa [orders,OeisA253187.cPairs] using hkm
  by_contra! hsmall
  have hcast : (z.natAbs : ℤ) ≤ B := by exact_mod_cast hsmall
  rw [Int.natCast_natAbs,abs_le] at hcast
  have mem : z ∈ indices := by simpa [indices] using hcast
  exact h t j hj (k,m) hm z mem x y hz

#print axioms sun_unbounded_index

end PolygonalIndexBarrier


namespace PolygonalIndexBarrier

/-- A small explicit progression forbidding third index zero for all six pairs. -/
theorem explicit_nonzero_index (t k m x y : ℕ) (hkm : (k,m) ∈ OeisA253187.cPairs) :
    Nat.polygonalNumber k x + Nat.generalizedPolygonalNumber k (-(y : ℤ)) +
      Nat.generalizedPolygonalNumber m 0 ≠ 32+1089*t := by
  intro eq
  have ks : k=5 ∨ k=6 ∨ k=7 := by
    simp [OeisA253187.cPairs] at hkm
    grind
  obtain ⟨U,V,h⟩ := PolygonalSquareIdentity.mixed_identity (show 4 ≤ k by omega) eq
  rcases ks with rfl | rfl | rfl
  · apply PolygonalPrimeBarrier.inert_residue (p := 11) (by decide) (by decide)
      (54+1836*(t : ℤ)) (U-4*V) (4*U+V)
    norm_num at h ⊢
    linear_combination 17*h
  · apply PolygonalPrimeBarrier.inert_residue (p := 3) (by decide) (by decide) (57+1936*t) U V
    norm_num at h ⊢
    linear_combination h
  · apply PolygonalPrimeBarrier.inert_residue (p := 11) (by decide) (by decide)
      (134+4500*(t : ℤ)) (5*U) (5*V)
    norm_num at h ⊢
    linear_combination 25*h

#print axioms explicit_nonzero_index

end PolygonalIndexBarrier
