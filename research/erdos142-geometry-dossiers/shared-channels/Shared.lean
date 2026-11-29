import Mathlib
namespace SharedChannels

theorem disjoint_branches {G : Type*} [AddCommGroup G] (A : Set G) (t : G)
    (avoid : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a+b+c ≠ t)
    (x : G) (hx : x ∈ A) : t-(x+x) ∉ A := by
  intro h
  exact avoid x hx x hx _ h (by abel)

theorem layer_bound (a b m : ℝ) (h : a≤b) (u : m≤2*b) :
    a/4+m/4 ≤ 3*b/4 := by linarith

theorem concentration (u v mass budget : ℝ) (h : mass ≤ u/2 + v/4 + (2*budget-u-v)/8) :
    3*(budget-u)/8 + (budget-v)/8 ≤ 3*budget/4 - mass := by linarith

theorem mixed_cost (s b : ℝ) :
    (1/2+s)*b+(1/2-2*s)*(b/2)=3*b/4 := by ring

theorem no_two_lifts (length : ℝ) (h : length ≤ 1/3) :
    length ≤ 1/2-length/2 := by linarith

#print axioms disjoint_branches
#print axioms layer_bound
#print axioms concentration
#print axioms mixed_cost
#print axioms no_two_lifts
end SharedChannels
