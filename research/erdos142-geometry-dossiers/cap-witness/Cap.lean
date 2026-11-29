import Mathlib
namespace CapWitness

theorem low_sum (x y z a b c : ℝ) (hs : x+y+z=3/2) (hz : a+b+c=0) :
    (27/40*(2*x-1/3)-17/100*a)+(27/40*(2*y-1/3)-17/100*b)
    +(27/40*(2*z-1/3)-17/100*c)=27/20 := by linarith

theorem large_state (a b c : ℝ) (hs : a+b+c=27/20)
    (hb : b≤411/800) (hc : c≤411/800) : 129/400≤a := by linarith

theorem internal_pattern : (2*(3/20:ℝ)+2*(3/20)-1/10=1/2) ∧
    (2*(1/5:ℝ)+2*(1/5)-3/10=1/2) ∧
    (5/8+5/8+(1/4:ℝ)=3/2) := by norm_num

theorem reflection_interval (L d x : ℝ) (hl : d≤L)
    (hx : L-d<x) (hy : x<L) : 0<2*L-d-x ∧ 2*L-d-x<L := by
  constructor <;> linarith

#print axioms low_sum
#print axioms large_state
#print axioms internal_pattern
#print axioms reflection_interval
end CapWitness
