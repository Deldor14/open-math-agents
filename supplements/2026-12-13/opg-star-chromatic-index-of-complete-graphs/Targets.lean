import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Sym.Sym2

/-! Target H1 copied verbatim with its three private predicates from the pending
reduction by @para1lel, commit 0587d28316e218df8e5221332feac7388c55aaea.
Source: https://github.com/lefttosolve2/open-math-agents/pull/256609
-/
namespace OMA.R_opg_star_chromatic_index_of_complete_graphs_R1
private def Separated {n : ℕ} (v : Fin 5 → Fin n) : Prop :=
  ∃ t : ℕ,
    ((v 0).val ≤ t ∧ (v 2).val ≤ t ∧ (v 4).val ≤ t ∧ t < (v 1).val ∧ t < (v 3).val) ∨
    ((v 1).val ≤ t ∧ (v 3).val ≤ t ∧ t < (v 0).val ∧ t < (v 2).val ∧ t < (v 4).val)

private def AlternatingSums {n : ℕ} (v : Fin 5 → Fin n) : Prop :=
  (v 0).val + (v 1).val = (v 2).val + (v 3).val ∧
    (v 1).val + (v 2).val = (v 3).val + (v 4).val

private def AlternatingLabels {n m : ℕ} (c : Sym2 (Fin n) → Fin m)
    (v : Fin 5 → Fin n) : Prop :=
  c s(v 0, v 1) = c s(v 2, v 3) ∧ c s(v 1, v 2) = c s(v 3, v 4)

/-- A bounded refinement for alternating-sum paths whose parity classes are separated by a cut. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, ∃ c : Sym2 (Fin n) → Fin A,
    ∀ v : Fin 5 → Fin n, Function.Injective v → AlternatingSums v → Separated v →
      ¬ AlternatingLabels c v

end OMA.R_opg_star_chromatic_index_of_complete_graphs_R1

namespace StarSum
/-- On arbitrarily large square grids, linearly many distinct (sum, label)
pairs force an arbitrarily large subgrid of two arithmetic progressions
of equal step whose labels are constant along each antidiagonal. -/
def Grid : Prop :=
  ∀ k C : ℕ, 0 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ (B : Type) [DecidableEq B] (f : Fin n × Fin n → B),
    (Finset.univ.image (fun p : Fin n × Fin n => (p.1.val + p.2.val, f p))).card ≤ C*n →
    ∃ (x y : Fin (k+1) → Fin n) (d : ℕ), 0 < d ∧
      (∀ i, (x i).val = (x 0).val + i.val*d ∧ (y i).val = (y 0).val + i.val*d) ∧
      ∀ i j u v : Fin (k+1), i.val + j.val = u.val + v.val → f (x i,y j) = f (x u,y v)
end StarSum
