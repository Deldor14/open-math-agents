import Init
namespace QuarticBits
/-- Balanced union of sets encoded by bit positions. -/
def marks (f : Nat → Nat) : Nat → Nat → Nat
  | 0, s => f s
  | d+1, s => marks f d s ||| marks f d (s+2^d)

def pronics (d : Nat) := marks (fun y => 1 <<< (y*(y+1))) d 0
def reps (d : Nat) :=
  let base := pronics d
  marks (fun u => base <<< (u*u)) d 0
def good (d : Nat) := reps d ^^^ (reps d &&& pronics d)
def shifted (d k : Nat) :=
  let v := good d
  v ||| marks (fun x => (v ||| (v <<< 1)) <<< (x^4)) k 1
def mask (N : Nat) := (1 <<< N)-1

end QuarticBits
