import OddShellFlanks

namespace SingleDivisor
open OddShellFlanks OddShellWitness

/-- Left endpoints, for a progression with span the diameter less k. -/
def starts (left core right : List Nat) (k : Nat) :=
  (List.range (k+1)).filter fun x =>
    left.contains x && core.contains (x+(369-k)/2) && right.contains (k-x)

theorem nineteen :
    starts leftC large leftD 19 = [6,13] ∧ starts leftD small leftC 19 = [0,6,13] := by decide

theorem closer :
    (List.range 9).all (fun i =>
      starts leftC large leftD (2*i+1) == starts leftD small leftC (2*i+1)) = true := by decide

theorem only_multiple (q d : Nat) (hq : 182 ≤ q) (hd : 0 < d)
    (divides : q+175 ∣ d) (fits : 2*d ≤ 369+2*q) : d=q+175 := by
  obtain ⟨j,rfl⟩ := divides
  have hj : j < 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left (q+175) h
    omega
  interval_cases j <;> simp_all

#print axioms nineteen
#print axioms closer
#print axioms only_multiple
end SingleDivisor
