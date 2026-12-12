import MonotoneWalks
import Mathlib.Data.Nat.Fib.Basic
namespace TruncatedSquare.SquareBounds
/-- Twice the count of north/east walks, expressed using Fibonacci numbers
and a third-period correction. -/
theorem twiceRenewal (n : ℕ) :
    2*renewal false n + (if n%3=1 then 1 else 0) =
    Nat.fib (n+1) + 4*Nat.fib n + (if n%3=0 then 1 else 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<4
    · interval_cases n <;> decide
    · obtain ⟨m,rfl⟩ : ∃ m, n=m+4 := ⟨n-4,by omega⟩
      have A := ih m (by omega)
      have B := ih (m+1) (by omega)
      have C := ih (m+2) (by omega)
      have f2 := @Nat.fib_add_two m
      have f3 := @Nat.fib_add_two (m+1)
      have f4 := @Nat.fib_add_two (m+2)
      have f5 := @Nat.fib_add_two (m+3)
      norm_num [Nat.add_assoc] at f2 f3 f4 f5 B C
      rw [renewal]
      simp only [Bool.false_eq_true,if_false,one_mul]
      have m3 : m%3=0 ∨ m%3=1 ∨ m%3=2 := by omega
      rcases m3 with k|k|k <;>
        simp only [Nat.add_mod m 1,Nat.add_mod m 2,Nat.add_mod m 4,k] at A B C ⊢ <;>
        norm_num [Nat.add_assoc] at A B C ⊢ <;> omega

theorem monotoneFibonacci (n : ℕ) :
    2*monotoneWalks n (0,0,2) [(0,0,2)] + (if n%3=1 then 1 else 0) =
    Nat.fib (n+1) + 4*Nat.fib n + (if n%3=0 then 1 else 0) := by
  rw [monotoneExact,twiceRenewal]

end TruncatedSquare.SquareBounds
