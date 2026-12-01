import OddShellWitness

namespace OddShellPump
def fcode : Nat := 218561894460685655641798111162193017763159852876764557121013210224126504168797880516260473839316851321125
def pcode : Nat := 20943509494755902284299468487507176390951246986338084

def f (j : Nat) : Int := (((fcode >>> (2*(j%174)))%4 : Nat) : Int)-1
def p (j : Nat) : Int := (((pcode >>> (j%174))%2 : Nat) : Int)
def weights : List Int := [1,1,1,1,1,1,0,0,0,0,1,0,0,0,0,0,-1,-1,-1,-1,-1,-1]
def binary (v : Int) : Bool := v==0 || v==1
def valid (j : Nat) : Bool :=
  let v := j%174+174
  let c := ((List.range 22).map (fun i => weights[i]! * f (v-i))).sum
  (f v).natAbs≤1 && binary (p v-f (v-10)) && (c-p v-p (v-1))%5==0

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
theorem loop_edges : (List.range 174).all valid = true := by decide
theorem all_steps (j : Nat) : valid j = true := by
  have hh := List.all_eq_true.mp loop_edges (j%174) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  simpa only [valid,Nat.mod_mod] using hh

open OddShellWitness in
def startF (j : Nat) : Int :=
  if j<11 then (if large.contains (20-j) then 1 else 0)-(if small.contains (20-j) then 1 else 0) else 0

open OddShellWitness in
theorem seed_connection :
    (List.range 21).all (fun i => f (173-i) == startF i) = true ∧
    p 173 = (if large.contains 10 then 1 else 0) := by decide
theorem mass_gain : ((List.range 174).map (fun i => 2*p i-f i)).sum = 170 := by decide

#print axioms loop_edges
#print axioms all_steps
#print axioms seed_connection
#print axioms mass_gain
end OddShellPump
