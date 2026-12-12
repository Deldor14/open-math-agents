import OMAStatements.S_oeis_a284486

/-! Independent statements for the supplemental A284486 kernel checks. -/
namespace A284486Targets
open OMA.S_oeis_a284486 Finset

def count (T : ℕ → ℕ → ℕ) (v D : ℕ) : ℕ :=
  (((Icc 1 D).product (Icc 1 D)).filter
    (fun P => P.1 + P.2 ≤ D ∧ T P.1 P.2 = v)).card

def incidence : Prop :=
  ∀ (T : ℕ → ℕ → ℕ), IsTable T → ∀ n v H : ℕ, 0 < v → 0 < H → H ≤ 2*n →
    let t := count T v (2*n)
    n*n ≤ n*v*2 + t*(H*(36*(2*n))) + (t*t)*(2*(2*n/H)+1)

def growth : Prop :=
  ∀ (T : ℕ → ℕ → ℕ), IsTable T → ∀ n v k : ℕ, 0 < v → 0 < k →
    2*v + 77*k^3 < n → k^2 < count T v (2*n)

def allInfinite : Prop :=
  ∀ (T : ℕ → ℕ → ℕ), IsTable T → ∀ v : ℕ, 0 < v →
    {A : ℕ × ℕ | IsCell A ∧ T A.1 A.2 = v}.Infinite

end A284486Targets
