import OddShellZero

namespace FiveDefects
open OddShellFlanks OddShellZero

def gaps : List Nat := [410,660,340,560,364]
set_option exponentiation.threshold 40000
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

theorem middle_values : (List.range 5).all (fun i =>
    raw (folds true 4) (737-i) == raw (folds false 4) (737-i) + gaps[i]!) = true := by decide

theorem isolated (q i h : Nat) (hq : 744≤q) (hh : h≤5)
    (lo : q*i≤738+4*q-h) (hi : 738+4*q-h-q*i<1477) : i=4 := by
  by_contra hn
  by_cases hs : i<4
  · have hb := Nat.mul_le_mul_left q (show i≤3 by omega)
    omega
  · have hb := Nat.mul_le_mul_left q (show 5 ≤ i by omega)
    omega

#print axioms middle_values
#print axioms isolated
end FiveDefects
