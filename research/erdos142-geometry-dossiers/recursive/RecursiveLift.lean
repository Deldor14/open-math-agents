import Mathlib
namespace RecursiveLift

theorem exclusion (a w u v h s t b : ℝ)
    (ha : 3*a+w = 3/2) (ht : u+v=h)
    (hs : s<a+w*u) (hr : t<a+w*v) (hb : b<a+w*(1-h)) : s+t+b<3/2 := by
  calc s+t+b < (a+w*u)+(a+w*v)+(a+w*(1-h)) := by linarith
    _ = 3/2 := by rw [←ht, ←ha]; ring

theorem invariant (a w u v h s t b : ℝ)
    (ha : 3*a+w=3/2) (hu : u+v+h=1)
    (hs : s<a+w*u) (ht : t<a+w*v) (hb : b<a+w*h) : s+t+b<3/2 := by
  calc s+t+b < (a+w*u)+(a+w*v)+(a+w*h) := by linarith
    _ = 3*a+w*(u+v+h) := by ring
    _ = 3/2 := by rw [hu]; linarith

theorem real_sum (x y z : ℝ) (k : ℤ) (lo : 0 < x+y+z) (hi : x+y+z < 9/4)
    (ht : x+y+z=1/2+(k:ℝ)) (no_small : x+y+z ≠ 1/2) : x+y+z=3/2 := by
  have l : (-1:ℤ)<k := by exact_mod_cast (show (-1:ℝ)<(k:ℝ) by linarith)
  have u : k<(2:ℤ) := by exact_mod_cast (show (k:ℝ)<(2:ℝ) by linarith)
  have hk : k ≠ 0 := by intro hk; apply no_small; rw [ht,hk]; norm_num
  have one : k=1 := by omega
  rw [ht,one]; norm_num

theorem rational_slope : 3*(61/210:ℚ)+22/35=3/2 := by norm_num

#print axioms exclusion
#print axioms invariant
#print axioms real_sum
#print axioms rational_slope
end RecursiveLift
