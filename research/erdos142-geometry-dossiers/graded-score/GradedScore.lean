import Mathlib

namespace GradedScore
theorem no_bad_triple (x y z u v h : ℝ)
    (hx : x < 3225+565*u) (hz : z < 3225+565*v)
    (hy : y < 3790-565*h) (hs : u+v=h) : x+y+z < 10240 := by linarith

theorem volume_identity (a b s : ℝ) (pos : 0 < b) :
    1-(s-a)/b=(a+b-s)/b := by field_simp; ring

theorem paired_interval (r x : ℝ) (hr : 0 ≤ r) (hs : r ≤ 1)
    (h₁ : r/2 < x) (h₂ : x < (r+1)/2) :
    0 < x ∧ x < 1 ∧ 0 < 2*x-r ∧ 2*x-r < 1 := by
  constructor
  · linarith
  constructor
  · linarith
  constructor <;> linarith

theorem mixed_sum {G : Type*} [AddCommGroup G] (a b t α : G)
    (h : (a+a)-b=(t+t)-α) : α-((t-a)+(t-a))=b := by
  calc
    _ = (a+a)-((t+t)-α) := by abel
    _ = b := by rw [←h]; abel

theorem threshold_arithmetic : 3*3225+565=10*1024 ∧ 10*4+1=41 ∧
    22*341*3<22*1024 := by decide

#print axioms no_bad_triple
#print axioms volume_identity
#print axioms paired_interval
#print axioms mixed_sum
#print axioms threshold_arithmetic
end GradedScore
