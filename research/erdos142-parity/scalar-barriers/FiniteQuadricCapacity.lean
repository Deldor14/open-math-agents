import HomometricQuadrics

/-! Exact three-progression-free capacity of the finite negative quadratic graph. -/

namespace Erdos142HomometricQuadrics
open Finset

variable {R : Type*} [Field R] [Fintype R] [DecidableEq R]

/-- The points of the negative quadric with first parameter in S. -/
def negativeStrip (S : Finset R) : Finset (Point R) :=
  (S ×ˢ (univ : Finset R)).image (fun v => negative v.1 v.2)

private theorem strip_mem {S : Finset R} {z : Point R} :
    z ∈ negativeStrip S ↔ ∃ i∈S, ∃ j, z=negative i j := by
  constructor
  · intro h
    obtain ⟨⟨i,j⟩,hv,rfl⟩ := mem_image.mp h
    exact ⟨i,(mem_product.mp hv).1,j,rfl⟩
  · rintro ⟨i,hi,j,rfl⟩
    exact mem_image.mpr ⟨(i,j),mem_product.mpr ⟨hi,mem_univ _⟩,rfl⟩

private theorem strip_card (S : Finset R) :
    (negativeStrip S).card = S.card * Fintype.card R := by
  rw [negativeStrip,card_image_of_injective,card_product,card_univ]
  rintro ⟨i,j⟩ ⟨x,y⟩ eq
  have first : i=x := congrArg Prod.fst eq
  have second : -j= -y := congrArg (fun v : Point R => v.2.1) eq
  exact Prod.ext first (neg_injective second)

private theorem free_strip (odd : (2:R)≠0) {S : Finset R} (free : ThreeAPFree (S : Set R)) :
    ThreeAPFree (negativeStrip S : Set (Point R)) := by
  intro a ha b hb c hc ap
  obtain ⟨i,hi,j,rfl⟩ := strip_mem.mp ha
  obtain ⟨x,hx,y,rfl⟩ := strip_mem.mp hb
  obtain ⟨k,hk,l,rfl⟩ := strip_mem.mp hc
  obtain ⟨h,_,direction⟩ := (negative_ap_iff odd i j x y k l).mp ap
  have same := free hi hx hk h
  subst x
  have second : j=y := by
    rcases direction with eq|eq
    · linear_combination -eq
    · linear_combination eq
  rw [second]

private def sectionAt (T : Finset (Point R)) (v : R) : Finset R :=
  univ.filter (fun x => negative x (x-v) ∈ T)

private theorem section_free (odd : (2:R)≠0) {T : Finset (Point R)}
    (free : ThreeAPFree (T : Set (Point R))) (v : R) :
    ThreeAPFree (sectionAt T v : Set R) := by
  intro x h₁ y h₂ z h₃ ap
  have gx := (mem_filter.mp h₁).2
  have gy := (mem_filter.mp h₂).2
  have gz := (mem_filter.mp h₃).2
  have lifted := (negative_ap_iff odd x (x-v) y (y-v) z (z-v)).mpr
    ⟨ap, by linear_combination ap, Or.inl (by ring)⟩
  exact congrArg Prod.fst (free gx gy gz lifted)

private theorem sections_cover (T : Finset (Point R))
    (sub : T⊆negativeStrip (univ : Finset R)) :
    T.card ≤ ∑ v : R, (sectionAt T v).card := by
  rw [← card_sigma]
  let key (z : Point R) : Σ _v : R, R := ⟨z.1+z.2.1,z.1⟩
  apply card_le_card_of_injOn key
  · intro z hz
    obtain ⟨i,_,j,rfl⟩ := strip_mem.mp (sub hz)
    apply mem_sigma.mpr
    refine ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    change negative i (i-(i + -j)) ∈ T
    rw [show i-(i + -j) = j by ring]
    exact hz
  · rintro a ha b hb eq
    obtain ⟨i,_,j,rfl⟩ := strip_mem.mp (sub ha)
    obtain ⟨x,_,y,rfl⟩ := strip_mem.mp (sub hb)
    have ex : i=x := congrArg (fun k : Σ _v : R, R => k.2) eq
    have dir : i + -j=x + -y := congrArg Sigma.fst eq
    have ey : j=y := by linear_combination ex-dir
    rw [ex,ey]

/-- Over every finite field of odd characteristic, the capacity of the
full graph is the size of the field times its one-dimensional capacity. -/
theorem negative_capacity (odd : (2:R)≠0) :
    addRothNumber (negativeStrip (univ : Finset R)) =
      Fintype.card R * addRothNumber (univ : Finset R) := by
  apply le_antisymm
  · obtain ⟨T,sub,card,free⟩ := addRothNumber_spec (negativeStrip (univ : Finset R))
    rw [←card]
    calc
      T.card ≤ ∑ v : R, (sectionAt T v).card := sections_cover T sub
      _ ≤ ∑ _v : R, addRothNumber (univ : Finset R) :=
        sum_le_sum fun v _ => (section_free odd free v).le_addRothNumber (subset_univ _)
      _ = _ := by simp
  · obtain ⟨S,_,card,free⟩ := addRothNumber_spec (univ : Finset R)
    have sub : negativeStrip S ⊆ negativeStrip (univ : Finset R) := by
      rintro z hz
      obtain ⟨i,_,j,rfl⟩ := strip_mem.mp hz
      exact strip_mem.mpr ⟨i,mem_univ _,j,rfl⟩
    simpa only [strip_card,card,Nat.mul_comm (addRothNumber (univ : Finset R))]
      using (free_strip odd free).le_addRothNumber sub

theorem negative_capacity_prime (p : ℕ) [Fact p.Prime] (hp : p≠2) :
    addRothNumber (negativeStrip (univ : Finset (ZMod p))) =
      p * addRothNumber (univ : Finset (ZMod p)) := by
  have odd : (2 : ZMod p) ≠ 0 := by
    intro zero
    have dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
    have prime : Nat.Prime p := Fact.out
    exact hp (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two |>.mp dvd)
  simpa using negative_capacity (R:=ZMod p) odd

#print axioms negative_capacity
#print axioms negative_capacity_prime
end Erdos142HomometricQuadrics
