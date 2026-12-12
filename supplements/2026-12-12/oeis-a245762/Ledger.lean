import CubeEncoding
import Std.Data.TreeMap.Lemmas
namespace CubeEight
abbrev Weights := Std.TreeMap Nat Nat
abbrev Books := Weights × Weights

def zeroWeights : Weights := ∅
def read (v : Weights) (e : E) := v.getD e.val 0
def bump (v : Weights) (e : E) (w : ℕ) : Weights := v.insert e.val (read v e + w)
def score (v : Weights) (f : E → ℕ) : ℕ := ∑ e, read v e*f e

def bumpMany (v : Weights) (ls : List E) (w : ℕ) := ls.foldl (fun tab e => bump tab e w) v
def source (row : ℕ) : E := Fin.ofNat 1024 row
def transversal (row : ℕ) : Dir := Fin.ofNat 8 (row/1024)
def mass (row : ℕ) : ℕ := row/8192
def blockers (mask row : ℕ) := (otherEdges (source row) (transversal row)).filter (free mask)
def validRow (mask row : ℕ) : Bool :=
  free mask (source row) && !witness (source row) &&
  decide (axis (source row) ≠ (transversal row).val) &&
  (otherEdges (source row) (transversal row)).all witness

def post (mask : ℕ) (v : Books) (row : ℕ) : Books :=
  (bump v.1 (source row) (mass row),bumpMany v.2 (blockers mask row) (mass row))

def gain (g : E → Bool) (e : E) : ℕ := if witness e = false ∧ g e = true then 1 else 0
def loss (g : E → Bool) (e : E) : ℕ := if witness e = true ∧ g e = false then 1 else 0

def audit (mask : ℕ) (rows : List ℕ) : Books := rows.foldl (post mask) (zeroWeights,zeroWeights)
def labels : List E := (List.range 1024).map (Fin.ofNat 1024)
private theorem labelsGeneral (n : ℕ) [NeZero n] :
    (List.range n).map (Fin.ofNat n) = List.finRange n := by
  apply List.ext_getElem
  · simp
  · intro j h h'
    have lt : j<n := by simpa using h'
    apply Fin.ext
    simp [Fin.ofNat,Nat.mod_eq_of_lt lt]
theorem labels_eq : labels = List.finRange 1024 := labelsGeneral 1024

def excess (den : ℕ) (v : Weights) := (labels.map (fun i => read v i-den)).sum

def check (mask den : ℕ) (rows : List ℕ) : Bool :=
  let v := audit mask rows
  rows.all (validRow mask) &&
  labels.all (fun e => !(free mask e && !witness e) || decide (den ≤ read v.1 e)) &&
  decide (excess den v.2 < den)

def count (g : E → Bool) : ℕ := ∑ e, (g e).toNat

end CubeEight
