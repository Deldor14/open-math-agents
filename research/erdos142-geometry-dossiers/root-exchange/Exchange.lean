import Mathlib

namespace RootExchange

theorem same_state (w g s y : ℝ) :
    w*(2*(3/2-2*y)-1/3)+g*(-2*s) = w*(8/3-4*y)-2*g*s := by ring

theorem physical_band (y : ℝ) (h : 1/2<y) (k : y<3/4) :
    0<3/2-2*y ∧ 3/2-2*y<1/2 := by constructor <;> linarith

theorem stability (base lost added : ℝ) (h : 2*added ≤ lost) :
    base-lost+added ≤ base-added ∧ lost+added ≤ 3*(base-(base-lost+added)) := by
  constructor <;> linarith

#print axioms same_state
#print axioms physical_band
#print axioms stability
end RootExchange
