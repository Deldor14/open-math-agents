import Six
import Integer
import Equiv
open OMA.S_mo_314983
namespace OnePlaneTargets
def sameSize : Prop := ∀ n (U : Finset Plane), OnePlane.UniversalAt n U →
  ∃ A : Fin U.card → OnePlane.ZPoint, OnePlane.CoversZ n U.card A
def exactBudget : Prop := ∀ n m, (∃ U : Finset Plane, U.card=m ∧ OnePlane.UniversalAt n U) ↔
  ∃ A : Fin m → OnePlane.ZPoint, OnePlane.CoversZ n m A
def sixSitesSuffice : Prop := ∃ U : Finset Plane, U.card=6 ∧ OnePlane.UniversalAt 6 U
def optimalSmall : Prop := ∀ n : ℕ, n≤6 → IsLeast {k : ℕ | ∃ U : Finset Plane, U.card=k ∧ OnePlane.UniversalAt n U} n
end OnePlaneTargets
namespace OnePlane
theorem normalize_whole : OnePlaneTargets.sameSize :=
  fun _ U hu => covered_iff.mp (encode_set U hu)
theorem exact_budget : OnePlaneTargets.exactBudget := by
  intro n m
  constructor
  · rintro ⟨U,rfl,hu⟩; exact normalize_whole n U hu
  · intro h
    obtain ⟨A,hA⟩ := covered_iff.mpr h
    exact decode_set hA
end OnePlane
