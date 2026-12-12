import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.Rat.Floor
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Push

/- Original definitions by @LAPRAI, statement blob d87c024241eb1313e731c56027d7713a51b2663b. -/
namespace OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament

/-- `G` is a tournament. -/
def IsTournament {V : Type} (G : Digraph V) : Prop :=
  (∀ v, ¬ G.Adj v v) ∧ ∀ u v, u ≠ v → (G.Adj u v ↔ ¬ G.Adj v u)

/-- `(a, b, c)` spans a transitive subtournament of order `3`: `a → b`, `b → c`, `a → c`. -/
def IsTT3 {V : Type} (G : Digraph V) (t : V × V × V) : Prop :=
  G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2 ∧ G.Adj t.1 t.2.2

/-- The three arcs of the triple `(a, b, c)`. -/
def arcs {V : Type} [DecidableEq V] (t : V × V × V) : Finset (V × V) :=
  {(t.1, t.2.1), (t.2.1, t.2.2), (t.1, t.2.2)}

end OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament

open OMA.S_opg_minimum_number_of_transitive_subtournaments_of_order_3_in_a_tournament
namespace Spokes

abbrev Goal {V : Type} [Fintype V] [DecidableEq V] (G : Digraph V) : Prop :=
  ∃ t : Fin ⌈((Fintype.card V : ℚ) * (Fintype.card V - 1) / 6 - Fintype.card V / 3)⌉₊ →
        V × V × V,
      (∀ i, IsTT3 G (t i)) ∧ ∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j))

def Away {V X : Type} (C : Fin 3 → X → V) (p : V × V) : Prop :=
  ∃ i j x y, p = (C i x, C j y) ∧ x ≠ y

def Packed {V X : Type} [DecidableEq V] [Fintype X] (G : Digraph V) (C : Fin 3 → X → V) : Prop :=
  ∃ t : Fin (3 * (Fintype.card X).choose 2) → V × V × V,
    (∀ i, IsTT3 G (t i)) ∧ (∀ i j, i ≠ j → Disjoint (arcs (t i)) (arcs (t j))) ∧
    ∀ i p, p ∈ arcs (t i) → Away C p

def Cycles {V X : Type} (G : Digraph V) (C : Fin 3 → X → V) : Prop :=
  (∀ i x j y, C i x = C j y → i = j ∧ x = y) ∧
  ∀ i x, G.Adj (C i x) (C (i+1) x)

def Extend : Prop :=
  ∀ {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] {r : ℕ},
    r ≤ 2 → Fintype.card V = 3 * Fintype.card X + r →
    ∀ (G : Digraph V), IsTournament G → ∀ C : Fin 3 → X → V, Cycles G C →
    ∀ e : Fin r ↪ V, (∀ j i x, e j ≠ C i x) → Packed G C → Goal G

def Matched {V X : Type} (G : Digraph V) (C : Fin 3 → X → V) (m : X → X → X) : Prop :=
  (∀ x, m x x = x) ∧ (∀ x y, m x y = m y x) ∧ (∀ x, Function.Injective (m x)) ∧
  ∀ i x y, G.Adj (C i x) (C (i+1) (m x y)) ↔ G.Adj (C i y) (C (i+1) (m x y))

def Build : Prop :=
  ∀ {V X : Type} [DecidableEq V] [Fintype X] (G : Digraph V), IsTournament G →
    ∀ C : Fin 3 → X → V, Cycles G C → ∀ m : X → X → X, Matched G C m → Packed G C

def OddClasses : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {k r : ℕ} [NeZero k],
    Odd k → r ≤ 2 → Fintype.card V = 3*k+r →
    ∀ G : Digraph V, IsTournament G → ∀ C : Fin 3 → ZMod k → V, Cycles G C →
    ∀ e : Fin r ↪ V, (∀ j i x, e j ≠ C i x) →
    (∀ i x y z, x+y = z+z → (G.Adj (C i x) (C (i+1) z) ↔ G.Adj (C i y) (C (i+1) z))) →
    Goal G

end Spokes
