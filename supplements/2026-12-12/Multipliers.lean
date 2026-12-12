import MomentTransfer

namespace A337121Moments
open Finset OMA.S_oeis_a337121

/-- A witness records its gap multiplier k, odd prime divisor m, and smaller
prime y. The multiplier can vary over one combined set of triples. -/
def valid (p : ℕ) (u : ℕ × ℕ × ℕ) : Prop :=
  let (k,m,y) := u
  m.Prime ∧ m ≠ 2 ∧ m < y ∧ y.Prime ∧
  0 < k ∧ k < m ∧ 2*y+k*m = p+m ∧ (y+k*m).Prime

/-- Different multipliers give disjoint counted representations, even when
the same input p or the same smaller prime is used. -/
theorem sum_families (p : ℕ) (s : Finset (ℕ × ℕ × ℕ))
    (ok : ∀ u ∈ s, valid p u) : s.card ≤ reps p := by
  let out (u : ℕ × ℕ × ℕ) := (u.2.2+u.1*u.2.1,u.2.2)
  apply card_le_card_of_injOn out
  · rintro ⟨k,m,y⟩ hu
    obtain ⟨pm,nm,my,py,kp,km,eq,px⟩ := ok _ hu
    have hg : PrimeFamily.Good p m y := ⟨pm,nm,my,py,k,kp,km,eq,px⟩
    obtain ⟨lx,ly,ax,ay,nx,ny,lr,sz,hs⟩ := PrimeFamily.pair hg
    have xe : p+m-y = y+k*m := by omega
    rw [xe] at lx ax nx lr sz hs
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr lx,mem_range.mpr ly⟩,ax,ay,nx,ny,lr,sz,hs⟩
  · rintro ⟨k,m,y⟩ h₁ ⟨j,l,z⟩ h₂ h
    obtain ⟨pm,_,_,_,_,_,e₁,_⟩ := ok _ h₁
    obtain ⟨_,_,_,_,_,_,e₂,_⟩ := ok _ h₂
    change (y+k*m,y) = (z+j*l,z) at h
    simp only [Prod.mk.injEq] at h
    obtain ⟨xx,yy⟩ := h
    subst z
    have ml : m = l := by omega
    subst l
    have kj : k*m = j*m := by omega
    have eq : k = j := Nat.eq_of_mul_eq_mul_right pm.pos kj
    subst j
    rfl

/-- The nonzero-residue fiber at 3 always contains at least one choice,
even as the even multiplier k=2h varies. The input residue is normalized
to one; the parameter t satisfies m=p-2t. -/
theorem good_mod_three (h : ZMod 3) : ∃ t : ZMod 3,
    1-2*t ≠ 0 ∧ (1-h)+(2*h-1)*t ≠ 0 ∧ (1+h)-(2*h+1)*t ≠ 0 := by
  revert h
  decide

theorem good_mod_two (h : ZMod 2) : ∃ t : ZMod 2,
    1-2*t ≠ 0 ∧ (1-h)+(2*h-1)*t ≠ 0 ∧ (1+h)-(2*h+1)*t ≠ 0 := by
  revert h
  decide


/-- For an odd prime the change of variable m=p-2t is invertible. Here p is
normalized to one. At most three residues of m are excluded for any k. -/
theorem valid_residues (q : ℕ) [Fact q.Prime] (k : ZMod q) :
    q-3 ≤ (univ.filter (fun m : ZMod q =>
      m ≠ 0 ∧ 1-(k-1)*m ≠ 0 ∧ 1+(k+1)*m ≠ 0)).card := by
  let B : Finset (ZMod q) := {0,(k-1)⁻¹,(-(k+1))⁻¹}
  have sub : univ \ B ⊆ univ.filter (fun m : ZMod q =>
      m ≠ 0 ∧ 1-(k-1)*m ≠ 0 ∧ 1+(k+1)*m ≠ 0) := by
    intro m hm
    have exc := (mem_sdiff.mp hm).2
    simp only [B,mem_insert,mem_singleton,not_or] at exc
    refine mem_filter.mpr ⟨mem_univ _,exc.1,?_,?_⟩
    · intro e
      exact exc.2.1 (inv_eq_of_mul_eq_one_right (sub_eq_zero.mp e).symm).symm
    · intro e
      apply exc.2.2
      have prod : -(k+1)*m=1 := by linear_combination -e
      exact (inv_eq_of_mul_eq_one_right prod).symm
  have nB : B.card ≤ 3 := card_le_three
  have bound := card_le_card sub
  rw [card_sdiff_of_subset (subset_univ _),card_univ,ZMod.card] at bound
  omega

#print axioms valid_residues

#print axioms sum_families
#print axioms good_mod_three
#print axioms good_mod_two
end A337121Moments
