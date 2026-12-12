import Targets

namespace LeafDP
open OMA.S_mo_376613

/-- A common set of small probes, independent of the trees, for each order bound
and palette size. Existence alone does not give a uniform TM2 generator. -/
def probes : Prop := ∀ n k : ℕ, ∃ Z : List (Fin k → ℕ), Z.length ≤ 4*n + 1 ∧
  (∀ z ∈ Z, ∀ i, z i ≤ 2*n) ∧
  ∀ A B : FiniteTree, A.n ≤ n → B.n ≤ n →
    (∀ z ∈ Z, MvPolynomial.eval z (chromaticIn A k) = MvPolynomial.eval z (chromaticIn B k)) →
    chromaticIn A k = chromaticIn B k
end LeafDP
