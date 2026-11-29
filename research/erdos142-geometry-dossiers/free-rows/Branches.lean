import Mathlib
namespace Branches

theorem extra_endpoint (x y t : ℝ) (hx : x ≤ 2*y-1-t) (hy : y < 1)
    (hxy : x ≥ t) (ht : t ≥ 0) :
    t ≤ 2*y-1-x ∧ 2*y-1-x < 1 := by constructor <;> linarith

theorem earlier_band (x z y b : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hy : y < (1+b)/2) (hr : x+z=2*y-1) : x < b ∧ z < b := by
  constructor <;> linarith

theorem one_low (x z y : ℝ) (hy : y<1) (hr : x+z=2*y-1) :
    x<1/2 ∨ z<1/2 := by by_contra! h; obtain ⟨h1,h2⟩:=h; linarith

theorem distinct_sign (a b : ℝ) (ha : a≠0) (h : b = -2*a) :
    ¬ ((a>0) ↔ (b>0)) := by
  intro he
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · have hb : b>0 := by linarith
    exact (not_lt_of_ge (le_of_lt hneg)) (he.mpr hb)
  · have hb := he.mp hpos
    linarith

theorem clique_collision {q : ℕ} (f : Fin (q+1) → Fin q) :
    ¬Function.Injective f := by
  intro h
  have hc := Fintype.card_le_of_injective f h
  simp only [Fintype.card_fin] at hc
  omega

#print axioms extra_endpoint
#print axioms earlier_band
#print axioms one_low
#print axioms distinct_sign
#print axioms clique_collision
end Branches
