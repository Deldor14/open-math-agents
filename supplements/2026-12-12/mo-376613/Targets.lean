import OMAStatements.S_mo_376613

namespace LeafDP
open OMA.S_mo_376613
open scoped Classical
noncomputable section

def Proper {V : Type} {k : ℕ} (G : SimpleGraph V) (c : V → Fin k) : Prop :=
  ∀ x y, G.Adj x y → c x ≠ c y

def partition {V : Type} [Fintype V] {k : ℕ} (G : SimpleGraph V) (w : V → Fin k → ℕ) :=
  ∑ c : V → Fin k, if Proper G c then ∏ x, w x (c x) else 0

def merge {k : ℕ} (a b : Fin k → ℕ) (i : Fin k) :=
  b i * ((∑ j, a j) - a i)

inductive Plan
| input
| graft (child parent : Plan)

namespace Plan
def size : Plan → ℕ
  | input => 1
  | graft a b => a.size + b.size

def row {k : ℕ} (z : Fin k → ℕ) : Plan → Fin k → ℕ
  | input => z
  | graft a b => merge (a.row z) (b.row z)

def total {k : ℕ} (z : Fin k → ℕ) (p : Plan) := ∑ i, p.row z i

/-- Arithmetic instructions for the row, allowing an accumulator initially zero.
At a graft, sum the child once, subtract each coordinate and multiply by the parent. -/
def ops (k : ℕ) : Plan → ℕ
  | input => 0
  | graft a b => a.ops k + b.ops k + 3*k

/-- Each row sum dominates the entries, partial sums and nonnegative differences. -/
def peak {k : ℕ} (z : Fin k → ℕ) : Plan → ℕ
  | input => ∑ i, z i
  | graft a b => max (max (a.peak z) (b.peak z)) ((graft a b).total z)
end Plan

def Smaller {V : Type} (G : SimpleGraph V) (v : V) : SimpleGraph {x // x ≠ v} :=
  G.induce {v}ᶜ

def update {V : Type} {k : ℕ} (w : V → Fin k → ℕ) (v : V)
    (u : {x // x ≠ v}) (x : {x // x ≠ v}) :=
  if x = u then merge (w v) (w u) else w x

def elimination : Prop :=
  ∀ {V : Type} [Fintype V] {k : ℕ} (G : SimpleGraph V) (w : V → Fin k → ℕ)
    (v : V) (u : {x // x ≠ v}), (∀ x, G.Adj v x ↔ x = u.val) →
    partition G w = partition (Smaller G v) (update w v u)

def compile : Prop := ∀ T : FiniteTree, ∃ p : Plan, p.size = T.n ∧
  ∀ k (z : Fin k → ℕ), p.total z = MvPolynomial.eval z (chromaticIn T k)

def complexity : Prop := ∀ (p : Plan) (k : ℕ) (z : Fin k → ℕ),
  p.ops k + k + 2*k = 3*k*p.size ∧
  p.peak z ≤ (∑ i, z i)^p.size

def bits : Prop := ∀ (p : Plan) (k b d : ℕ) (z : Fin k → ℕ), k ≤ 2^d →
  (∀ i, z i ≤ 2^b) → p.peak z ≤ 2^((d+b)*p.size)
end
end LeafDP
