import OMAStatements.S_oeis_a249565
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Fib.Basic

namespace SquareWalkStatement
open OMA.S_oeis_a249565 Filter Topology

/-- All prefix vertices are retained. The candidate neighbours are exactly
those of the original graph and must have nondecreasing x+y. -/
def directed : ℕ → Vertex → List Vertex → ℕ
  | 0,_,_ => 1
  | k+1,v,used => ((neighbors v).map fun w =>
      if w ∉ used ∧ v.1+v.2.1 ≤ w.1+w.2.1 then directed k w (w::used) else 0).sum

def exactCount : Prop := ∀ n : ℕ,
    2*directed n (0,0,2) [(0,0,2)] + (if n%3=1 then 1 else 0) =
    Nat.fib (n+1) + 4*Nat.fib n + (if n%3=0 then 1 else 0)

def boundedRate : Prop := ∃ μ : ℝ,
    Tendsto (fun n : ℕ => Real.rpow (a n : ℝ) (1/(n:ℝ))) atTop (𝓝 μ) ∧
    (1+Real.sqrt 5)/2 ≤ μ ∧ μ ≤ 189933/100000 ∧
    ∀ r : ℝ, 1 ≤ r → 2*r^2+2*r+2 ≤ r^4 → μ ≤ r

end SquareWalkStatement
