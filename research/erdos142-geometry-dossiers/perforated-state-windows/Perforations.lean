import Mathlib
namespace PerforatedWindows

theorem witness {G : Type*} [AddCommGroup G] (x z q r : G)
    (hp : x + z + r = 0) (hq : q + q + r = 0) (hz : z = 0) (hc : q = 0) :
    x = 0 := by
  simpa [hz, hc] using (add_right_cancel (hp.trans hq.symm) : x + z = q + q)

theorem left_probe (p l x z : ℝ) (hp : 0 ≤ p) (hpx : p < x) (hxl : x ≤ l)
    (hl : l ≤ 1/8) (hz : 1/4 < z) (hZ : z < 3/8) :
    l < (x+z)/2 ∧ (x+z)/2 < p+1/4 := by constructor <;> linarith

theorem right_probe (p x z : ℝ) (hp : p < 1/4) (hx : 1/2 ≤ x)
    (hz : p < z) (hZ : z < 2*p+1/2-x) :
    z < 1/2 ∧ p < (x+z)/2 ∧ (x+z)/2 < p+1/4 := by
  refine ⟨?_, ?_, ?_⟩ <;> linarith

theorem free_suffix (p h x z q : ℝ) (hh : h < p/2) (hx : p+1/2-2*h < x)
    (hz : p < z) (hq : q ≤ p+1/4-h) : 1/2 < x ∧ 2*q < x+z := by
  constructor <;> linarith

#print axioms witness
#print axioms left_probe
#print axioms right_probe
#print axioms free_suffix
end PerforatedWindows

namespace PerforatedWindows
theorem mixed_witness (p l x q : ℝ) (hp : 0 ≤ p) (hx : p < x)
    (hxl : x ≤ l) (hl : l ≤ 1/8)
    (hmin : (1/4+p+x)/2 < q) (hmax : q < 1/4) :
    l < q ∧ p < q ∧ q < p+1/4 ∧ p+1/4 < 2*q-x ∧ 2*q-x < 1/2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith

theorem mixed_margin (a p : ℝ) (hp : p ≤ a) (ha : a ≤ 1/8) :
    (53/200)*(1/8-a) ≤ (27/100)*(1/8-(p+a)/2) := by linarith

#print axioms mixed_witness
#print axioms mixed_margin
end PerforatedWindows

namespace PerforatedWindows
theorem anchor_partner (s t y : ℝ) (hs : -(3/8) ≤ s) (hS : s ≤ 5/8)
    (ht : -(5/4) ≤ t) (hT : t ≤ 3/4) (hy : 0 < y)
    (hyS : s-1/2 < y) (hY : y < 1/2) (hYs : y < 1/2+s) :
    -(3/8) < -s/2 ∧ -s/2 < 1/4 ∧ -(5/4) < -t/2 ∧ -t/2 < 3/4 ∧
    0 < (1/2-y)/2 ∧ (1/2-y)/2 < 1/2 ∧ (1/2-y)/2 < 1/2-s/2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

#print axioms anchor_partner
end PerforatedWindows
