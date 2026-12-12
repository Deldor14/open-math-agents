import OMAStatements.S_mo_401706

namespace MatchingTargets
open OMA.S_mo_401706

def square {n : ℕ} (a : Fin n → Fin n → Bool) : BipartiteGraph := ⟨n,n,a⟩

def MaskBoard {n : ℕ} (bits : Fin n → Bool) : BipartiteGraph := square
  (fun i j => if j.val = 0 then bits i else decide (j.val ≤ i.val+1))

def fixedRange : Prop := ∀ t k : ℕ,
  (∃ bits : Fin (t+1) → Bool, matchingCount (MaskBoard bits) = k) ↔ k ≤ 2^t

def compareColumns : Prop := ∀ {n : ℕ} (a b : Fin n → Fin n → Bool) (c : Fin n),
  matchingCount (square a) = 1 → (∀ i j, j ≠ c → b i j = a i j) →
  matchingCount (square b) ≤ 2^(n-1)

def optimal : Prop := ∀ t K : ℕ,
  (∃ (c : Fin (t+1)) (background : Fin (t+1) → Fin (t+1) → Bool), ∀ k ≤ K,
    ∃ b : Fin (t+1) → Fin (t+1) → Bool,
      (∀ i j, j ≠ c → b i j = background i j) ∧ matchingCount (square b) = k) ↔ K ≤ 2^t

def quadratic : Prop := ∀ G H : BipartiteGraph, ∃ B : BipartiteGraph,
  matchingCount B = matchingCount G + matchingCount H ∧
  (encodeGraph B).length ≤ (encodePair (G,H)).length^2

def compact : Prop := ∀ G H : BipartiteGraph,
  let L := (encodePair (G,H)).length
  let m := Nat.sqrt L * Nat.clog 2 (Nat.sqrt L)
  ∃ B : BipartiteGraph, matchingCount B = matchingCount G + matchingCount H ∧
    B.leftSize = m+2 ∧ B.rightSize = m+2 ∧ (encodeGraph B).length ≤ (m+4)^2
end MatchingTargets
