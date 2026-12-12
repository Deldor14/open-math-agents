import Mathlib.Data.Nat.Basic

namespace Mixed718

structure State where
  den : ℕ
  num : ℕ
  coeff : ℕ
  ok : Bool
  deriving DecidableEq, Repr

def initial : State := ⟨1,0,0,true⟩

/-- At step j the power coefficient is 2^j - 2, starting with 0 at j = 1. -/
def advance (p scale : ℕ) (nodes : List ℕ) (j : ℕ) (s : State) : State :=
  let q := scale*p
  let g := j.gcd scale
  let unit := j/g
  let d := unit*s.den%q
  let u := (unit*s.num+s.den*(scale/g)*s.coeff)%q
  ⟨d,u,(2*s.coeff+2)%q,s.ok && (d%p != 0) && ((u == 0) == nodes.contains j)⟩

def block (p scale : ℕ) (nodes : List ℕ) (start : ℕ) (s : State) : ℕ → State
  | 0 => s
  | k+1 => advance p scale nodes (start+k) (block p scale nodes start s k)

theorem block_append (p scale : ℕ) (nodes : List ℕ) (start a b : ℕ) (s : State) :
    block p scale nodes start s (a+b) = block p scale nodes (start+a) (block p scale nodes start s a) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change advance p scale nodes (start+(a+b)) (block p scale nodes start s (a+b)) = advance p scale nodes ((start+a)+b) _
    rw [ih,Nat.add_assoc]

theorem extendBlock {p scale n : ℕ} {nodes : List ℕ} (size : ℕ) {s t : State}
    (prev : block p scale nodes 1 initial n = s) (next : block p scale nodes (1+n) s size = t) :
    block p scale nodes 1 initial (n+size) = t := by rw [block_append,prev,next]

def good (p scale B : ℕ) (nodes : List ℕ) := (block p scale nodes 1 initial B).ok=true

theorem data_of_good {p scale B j : ℕ} {nodes : List ℕ} (v : good p scale B nodes) (lo : 0<j) (hi : j≤B) :
    let s := block p scale nodes 1 initial j
    s.den%p≠0 ∧ (s.num=0 ↔ j∈nodes) := by
  induction B with
  | zero => omega
  | succ B ih =>
    change (advance p scale nodes (1+B) (block p scale nodes 1 initial B)).ok=true at v
    simp only [advance,Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at v
    by_cases last : j=B+1
    · subst j
      simp only [block,advance,show 1+B=B+1 by omega] at *
      obtain ⟨⟨_,nd⟩,eq⟩ := v
      refine ⟨nd,?_⟩
      rw [←List.contains_iff_mem,←eq,beq_iff_eq]
    · exact ih v.1.1 (by omega)

end Mixed718
