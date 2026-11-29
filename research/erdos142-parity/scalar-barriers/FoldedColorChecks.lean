import Mathlib.Tactic

namespace FoldedColorChecks

def color (e : ℤ) (r : ℕ) := if r = 0 then e else e+2*101^r
def sign (a : ℤ) : ℤ := if a < 0 then -1 else 1
def alpha (e a : ℤ) := sign a * color e a.natAbs
def beta (m : ℕ) (e b : ℤ) :=
  sign b * (color e (m-b.natAbs) - color e m + 1)

def validProfile (m : ℕ) (e : ℤ) (a u b v : ℤ) : Bool :=
  let endpointA := a + m*u
  let endpointB := b + m*v
  let f := fun (i : ℕ) => alpha e (a+i*u) + beta m e (b+i*v)
  decide (endpointA.natAbs ≤ m ∧ endpointB.natAbs ≤ m) &&
    (List.range (m-1)).all (fun j => f j + f (j+2) == 2*f (j+1))

/-- Every bounded band run of length m+1 is parametrized by these starts and steps. -/
def check (m : ℕ) (e : ℤ) : Prop :=
  ∀ x y : Fin (2*m+1), ∀ p q : Fin 5,
    validProfile m e ((x.val : ℤ)-m) ((p.val : ℤ)-2)
      ((y.val : ℤ)-m) ((q.val : ℤ)-2) = true → p.val=2 ∧ q.val=2

instance (m : ℕ) (e : ℤ) : Decidable (check m e) := by unfold check; infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem length_four : check 3 1 ∧ check 3 2 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem length_five : check 4 1 ∧ check 4 2 := by decide +kernel

#print axioms length_four
#print axioms length_five
end FoldedColorChecks
