import Mathlib

/-! Local factors for the three forms t, p-2t and 2p-3t in the k=2 family
of Deldor14's All337 (archive b91a7fd2e59f55849e16c3df999a90493bf31641).
The first and second configurations share the prime variable p. -/

namespace A337121Moments
open Finset
variable {q : ℕ} [Fact q.Prime]

def regular (p t : ZMod q) : Prop :=
  t ≠ 0 ∧ p-2*t ≠ 0 ∧ 2*p-3*t ≠ 0

def fiber (p : ZMod q) : Finset (ZMod q) :=
  univ.filter (fun t => decide (t ≠ 0 ∧ p-2*t ≠ 0 ∧ 2*p-3*t ≠ 0))

theorem mem_fiber {p t : ZMod q} : t ∈ fiber p ↔ regular p t := by simp [fiber,regular]

theorem scale {p : ZMod q} (hp : p ≠ 0) (t : ZMod q) :
    regular p (p*t) ↔ regular 1 t := by
  unfold regular
  rw [show p-2*(p*t) = p*(1-2*t) by ring, show 2*p-3*(p*t) = p*(2-3*t) by ring]
  simp [hp]

theorem fiber_card {p : ZMod q} (hp : p ≠ 0) : (fiber p).card = (fiber (1:ZMod q)).card := by
  symm
  apply card_bij (fun t _ => p*t)
  · intro t ht
    exact mem_fiber.mpr ((scale hp t).mpr (mem_fiber.mp ht))
  · intro t _ u _ h
    exact mul_left_cancel₀ hp h
  · intro u hu
    have can : p*(u/p) = u := by field_simp
    refine ⟨u/p, mem_fiber.mpr ((scale hp _).mp ?_),can⟩
    rw [can]
    exact mem_fiber.mp hu

theorem fiber_two : (fiber (1:ZMod 2)).card = 1 := by decide
theorem fiber_three : (fiber (1:ZMod 3)).card = 1 := by decide

theorem fiber_large (hq : 3 < q) : (fiber (1:ZMod q)).card = q-3 := by
  have two : (2:ZMod q) ≠ 0 := by
    change ((2:ℕ):ZMod q) ≠ 0
    exact fun e => Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff 2 q).mp e)
  have three : (3:ZMod q) ≠ 0 := by
    change ((3:ℕ):ZMod q) ≠ 0
    exact fun e => Nat.not_dvd_of_pos_of_lt (by decide) hq ((ZMod.natCast_eq_zero_iff 3 q).mp e)
  let r : ZMod q := 1/2
  let s : ZMod q := 2/3
  have rr : 2*r = 1 := by dsimp [r];field_simp
  have ss : 3*s = 2 := by dsimp [s];field_simp
  have rn : r ≠ 0 := by intro h;rw [h,mul_zero] at rr;exact zero_ne_one rr
  have sn : s ≠ 0 := by intro h;rw [h,mul_zero] at ss;exact two ss.symm
  have rs : r ≠ s := by
    intro eq
    rw [← eq] at ss
    apply one_ne_zero (α:=ZMod q)
    linear_combination 3*rr-2*ss
  have eq : fiber (1:ZMod q) = univ \ {0,r,s} := by
    ext t
    rw [mem_fiber]
    simp only [regular,mul_one,mem_sdiff,mem_univ,mem_insert,mem_singleton,true_and]
    have h₁ : 1-2*t = 0 ↔ t = r := by
      rw [sub_eq_zero,← rr,mul_right_inj' two,eq_comm]
    have h₂ : 2-3*t = 0 ↔ t = s := by
      rw [sub_eq_zero,← ss,mul_right_inj' three,eq_comm]
    tauto
  rw [eq,card_sdiff_of_subset (subset_univ _)]
  simp [ZMod.card,ne_comm.mp rn,ne_comm.mp sn,rs]

/-- Joint residue counts for one and two triples. Excluding p=0 imposes the
same prime weight on both. For each nonzero p the two choices are independent. -/
theorem local_counts (q : ℕ) [Fact q.Prime] :
    (∑ p ∈ (univ.erase (0:ZMod q)), (fiber p).card) =
        (q-1)*(fiber (1:ZMod q)).card ∧
    (∑ p ∈ (univ.erase (0:ZMod q)), ((fiber p) ×ˢ (fiber p)).card) =
        (q-1)*(fiber (1:ZMod q)).card^2 := by
  constructor
  · trans ∑ _p ∈ (univ.erase (0:ZMod q)), (fiber (1:ZMod q)).card
    · exact sum_congr rfl fun p hp => fiber_card (ne_of_mem_erase hp)
    · simp [ZMod.card]
  · trans ∑ _p ∈ (univ.erase (0:ZMod q)), (fiber (1:ZMod q)).card^2
    · apply sum_congr rfl
      intro p hp
      rw [card_product,fiber_card (ne_of_mem_erase hp),pow_two]
    · simp [ZMod.card]

#print axioms fiber_large
#print axioms local_counts
end A337121Moments
