import OMAStatements.S_mo_457553

namespace TensorGap
open OMA.S_mo_457553 SimpleGraph
open scoped Classical ENat
noncomputable section
variable {X Y : Type}

def ind (P : Prop) : ℚ := if P then 1 else 0

def closed (G : SimpleGraph X) (s : X → Prop) (x : X) :=
  s x ∨ ∃ u, G.Adj x u ∧ s u

def safe (G : SimpleGraph X) (s : X → Prop) := ∀ x u, G.Adj x u → s x → ¬ s u

def mass [Fintype X] (w : X → ℚ) (s : X → Prop) := ∑ x, w x * ind (s x)

def expands [Fintype X] (G : SimpleGraph X) (w : X → ℚ) (r : ℚ) :=
  ∀ s, safe G s → r * mass w s ≤ mass w (closed G s)

def lost [Fintype X] [Fintype Y] (w : X → ℚ) (u : Y → ℚ) (D : Set (X × Y)) :=
  ∑ x, ∑ y, w x * u y * ind ((x,y) ∈ D)

/-- The weighted cost of a set whose removal permits q colours. -/
def deletion : Prop := ∀ {X Y : Type} [Fintype X] [Fintype Y] (G : SimpleGraph X)
    (H : SimpleGraph Y) (q : ℕ) (w : X → ℚ) (u : Y → ℚ) (p r : ℚ),
    (∀ x, 1 ≤ w x) → (∀ y, 1 ≤ u y) → 0 ≤ p → 0 ≤ r →
    ¬ G.Colorable q → ¬ H.Colorable q →
    expands G w (q+p) → expands H u (q+r) →
    ∀ D : Set (X × Y), ((tensorProd G H).induce Dᶜ).Colorable q →
      2*p*((∑ x, w x) - lost w u D) + 2*r*((∑ y, u y) - lost w u D) ≤ q * lost w u D

/-- A necessary condition at chromatic number q+1, at any selected pair of vertices. -/
def critical : Prop := ∀ {X Y : Type} [Fintype X] [Fintype Y] (G : SimpleGraph X)
    (H : SimpleGraph Y) (q : ℕ), (tensorProd G H).chromaticNumber = (q : ℕ∞) + 1 →
    IsVertexCritical (tensorProd G H) →
    ∀ (w : X → ℚ) (u : Y → ℚ) (p r : ℚ), (∀ x, 1 ≤ w x) → (∀ y, 1 ≤ u y) →
    0 ≤ p → 0 ≤ r → expands G w (q+p) → expands H u (q+r) →
    ∀ a b, 2*p*((∑ x, w x) - w a * u b) + 2*r*((∑ y, u y) - w a * u b) ≤ q * (w a * u b)

/-- Expansion in just one factor needs to be strict. -/
def obstruction : Prop := ∀ {X Y : Type} [Fintype X] [Fintype Y] (G : SimpleGraph X)
    (H : SimpleGraph Y) (q : ℕ), 0 < q → 1 < Fintype.card X →
    (tensorProd G H).chromaticNumber = (q : ℕ∞) + 1 →
    (∀ s, safe G s → (∃ x, s x) →
      (q : ℚ) * mass (fun _ => 1) s < mass (fun _ => 1) (closed G s)) →
    expands H (fun _ => 1) q → ¬ IsVertexCritical (tensorProd G H)
end
end TensorGap
