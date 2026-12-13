import Targets

namespace StarSum

def left {n : ℕ} (x : Fin n) : Fin (2*n) := ⟨x.val,by omega⟩
def right {n : ℕ} (y : Fin n) : Fin (2*n) := ⟨n+y.val,by omega⟩

/-- On the edges across the middle cut, the number of distinct pairs
(local endpoint sum, color) is superlinear unless the coloring admits
a separated alternating path of four edges. The local sum differs from
the global sum by the constant n. -/
def Obstruction : Prop :=
  ∀ C : ℕ, 0 < C → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ A : ℕ,
    ∀ c : Sym2 (Fin (2*n)) → Fin A,
    (Finset.univ.image (fun p : Fin n × Fin n =>
      (p.1.val + p.2.val, c s(left p.1,right p.2)))).card ≤ C*n →
    ∃ v : Fin 5 → Fin (2*n), Function.Injective v ∧
      (v 0).val < n ∧ (v 2).val < n ∧ (v 4).val < n ∧ n ≤ (v 1).val ∧ n ≤ (v 3).val ∧
      (v 0).val + (v 1).val = (v 2).val + (v 3).val ∧
      (v 1).val + (v 2).val = (v 3).val + (v 4).val ∧
      c s(v 0,v 1) = c s(v 2,v 3) ∧ c s(v 1,v 2) = c s(v 3,v 4)

end StarSum
