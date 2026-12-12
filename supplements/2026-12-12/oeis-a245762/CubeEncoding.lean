import Mathlib
import WitnessData
namespace CubeEight
abbrev E := Fin 1024
abbrev Dir := Fin 8
def axis (e : E) : ℕ := e.val / 128
def base (e : E) : ℕ :=
  let p := 2 ^ axis e
  let t := e.val % 128
  (t/p)*(2*p) + t%p

def key (x i : ℕ) : E :=
  let p := 2^i
  Fin.ofNat 1024 (128*i + (x/(2*p))*p + x%p)

def otherEdges (e : E) (j : Dir) : List E :=
  let i := axis e
  let x := base e
  [key (x ^^^ 2^j.val) i,key x j.val,key (x ^^^ 2^i) j.val]

def witness (e : E) : Bool := witnessBits.testBit e.val
def free (mask : ℕ) (e : E) : Bool := mask.testBit (axis e)
def SquareFree (g : E → Bool) : Prop :=
  ∀ (e : E) (j : Dir), axis e ≠ j.val → g e = true → ∃ b ∈ otherEdges e j, g b = false
def Agrees (mask : ℕ) (g : E → Bool) : Prop :=
  ∀ e, free mask e = false → g e = witness e

end CubeEight
