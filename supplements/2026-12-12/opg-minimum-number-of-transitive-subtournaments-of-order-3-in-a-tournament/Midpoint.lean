import Build
import Extension
import Guard

/- For any odd k, use the midpoint in ℤ/kℤ. This does not require k prime.
Background: Yuster's integral packing conjecture, and PanPapag's midpoint
colouring and matching constructions in desk notes 39148 and 42674. -/
open OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament
namespace Spokes

theorem odd_classes : OddClasses := by
  intro V _ _ k r _ odd hr hn G T C d e he pairs
  have inv : (2 : ZMod k) * (2 : ZMod k)⁻¹ = 1 := by
    simpa using ZMod.coe_mul_inv_eq_one 2 odd.coprime_two_left
  let m := fun x y : ZMod k => (x+y) * (2 : ZMod k)⁻¹
  have twice : ∀ x y, x + y = m x y + m x y := by
    intro x y
    unfold m
    rw [← two_mul, mul_left_comm, inv, mul_one]
  have mm : Matched G C m := by
    refine ⟨?_,?_,?_,fun i x y => pairs i x y _ (twice x y)⟩
    · intro x
      unfold m
      rw [← mul_two, mul_assoc, inv, mul_one]
    · intro x y
      unfold m
      rw [add_comm]
    · intro x y z eq
      apply add_left_cancel (a := x)
      rw [twice x y, twice x z, eq]
  apply extend hr (by rw [ZMod.card]; exact hn) G T C d e he
  exact build G T C d m mm

end Spokes
#oma_guard proof Spokes.odd_classes Spokes.OddClasses
#print axioms Spokes.odd_classes
