import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

/-!
# The 32-cap icosahedral covering of the sphere

Source: https://mathoverflow.net/questions/435078
Question by Oscar Lanzi. Lean formalization: @ryouiki.

The final paragraph conjectures that the 32 centers given by the vertices and
radially projected face centers of a regular icosahedron admit a strict improvement.
On the unit sphere, chord length is `2 sin(θ / 2)` at angular separation `θ`.
It is strictly increasing for angles from zero to π, so the two radii give the
same comparison of coverings.
-/

namespace OMA.S_mo_435078

abbrev Space := EuclideanSpace ℝ (Fin 3)

noncomputable def point (x y z : ℝ) : Space := WithLp.toLp 2 ![x, y, z]

/-- A regular icosahedron of edge length 2 centered at the origin. -/
def vertices : Set Space :=
  let φ := (1 + Real.sqrt 5) / 2
  {v | ∃ s t : ℝ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
    (v = point 0 s (t * φ) ∨ v = point (t * φ) 0 s ∨ v = point s (t * φ) 0)}

noncomputable def radial (v : Space) : Space := ‖v‖⁻¹ • v

/-- Three pairwise adjacent vertices form one of the twenty triangular faces.
Their sum points from the origin through the face centroid. -/
def centers : Set Space :=
  radial '' vertices ∪
    {x | ∃ a ∈ vertices, ∃ b ∈ vertices, ∃ c ∈ vertices,
      dist a b = 2 ∧ dist b c = 2 ∧ dist c a = 2 ∧ x = radial (a + b + c)}

/-- The largest nearest-center chord distance on the unit sphere. -/
noncomputable def coveringRadius (C : Set Space) : ℝ :=
  sSup ((fun x : Space => Metric.infDist x C) '' Metric.sphere (0 : Space) 1)

end OMA.S_mo_435078

open OMA.S_mo_435078
open scoped RealInnerProductSpace
noncomputable section
namespace Caps

def p : ℝ := (1+Real.sqrt 5)/2
def N := Real.sqrt (p+2)
def R := Real.sqrt 3
def t := p*(N/R-1)
def A := point 0 1 p
def F := point (p-1) 0 p
def M := point 0 0 1
def H := point 0 t 1
def K := (p/R)/‖H‖

def Support : Prop :=
  ∀ x : Space, ‖x‖ = 1 → ∃ y ∈ centers, ‖y‖ = 1 ∧ K ≤ ⟪x,y⟫

def Upper : Prop :=
  let φ : ℝ := (1 + Real.sqrt 5) / 2
  let slope := φ * (Real.sqrt (φ+2) / Real.sqrt 3 - 1)
  let cutoff := (φ / Real.sqrt 3) / ‖point 0 slope 1‖
  coveringRadius centers ≤ Real.sqrt (2-2*cutoff)
end Caps
