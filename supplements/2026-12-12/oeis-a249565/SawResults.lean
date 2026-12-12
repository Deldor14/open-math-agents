import SawStatements
import MonotoneFormula
import ConnectiveBounds

namespace TruncatedSquare.SquareBounds
open OMA.S_oeis_a249565 SquareWalkStatement
theorem directed_eq (n : ℕ) (v : Vertex) (u : List Vertex) :
    directed n v u = monotoneWalks n v u := by
  induction n generalizing v u with
  | zero => rfl
  | succ n ih =>
    have N : neighbors v = [atPort v (v.2.2+1),atPort v (v.2.2+3),cross v] := by
      obtain ⟨x,y,d⟩ := v
      fin_cases d <;> rfl
    have H : v.1+v.2.1 ≤ (cross v).1+(cross v).2.1 ↔ v.2.2.val<2 := by
      obtain ⟨x,y,d⟩ := v
      fin_cases d <;> simp +arith [cross]
    have T (e : Dir) :
        (if atPort v e ∉ u ∧ v.1+v.2.1 ≤ (atPort v e).1+(atPort v e).2.1
          then directed n (atPort v e) (atPort v e::u) else 0) =
        (if atPort v e ∈ u then 0 else monotoneWalks n (atPort v e) (atPort v e::u)) := by
      have E : v.1+v.2.1 ≤ (atPort v e).1+(atPort v e).2.1 := le_rfl
      by_cases mem : atPort v e ∈ u <;> simp [mem,E,ih]
    rw [directed,monotoneWalks,N]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [T,T]
    simp only [H,ih,and_comm,Nat.add_assoc]

theorem fibonacciCertificate : SquareWalkStatement.exactCount := by
  intro n
  rw [directed_eq]
  exact monotoneFibonacci n

theorem connectiveCertificate : SquareWalkStatement.boundedRate :=
  ⟨TruncatedSquare.mu,TruncatedSquare.rootLimit,goldenLower,rationalUpper,upperRate⟩
end TruncatedSquare.SquareBounds
