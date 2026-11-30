import Mathlib.Tactic

namespace FoldedResidueIdentity

/-- With the ordered diagonal removed, unordered pairs contribute twice. -/
theorem midpoint_identity {R : Type*} [CommRing R]
    (p q p₂ q₂ u v : R) (hp : p^2 - p₂ = 2*u) (hq : q^2 - q₂ = 2*v) :
    p^2*q₂ + q^2*p₂ = (p*q)^2 + p₂*q₂ - 4*(u*v) := by
  calc
    _ = (p*q)^2 + p₂*q₂ - (p^2-p₂)*(q^2-q₂) := by ring
    _ = _ := by rw [hp,hq]; ring

/-- The correction is invisible over integers modulo four. -/
theorem midpoint_mod_four {R : Type*} [CommRing R] (four : (4 : R) = 0)
    (p q p₂ q₂ u v : R) (hp : p^2 - p₂ = 2*u) (hq : q^2 - q₂ = 2*v) :
    p^2*q₂ + q^2*p₂ = (p*q)^2 + p₂*q₂ := by
  rw [midpoint_identity p q p₂ q₂ u v hp hq, four]
  simp

/-- The identity for a norm fiber requires no field division. -/
theorem trace_identity {R : Type*} [CommRing R] (p q u v : R) (same : p*q=u*v) :
    p*((p+q)-(u+v)) = (p-u)*(p-v) := by
  linear_combination same

#print axioms midpoint_identity
#print axioms midpoint_mod_four
#print axioms trace_identity
end FoldedResidueIdentity
