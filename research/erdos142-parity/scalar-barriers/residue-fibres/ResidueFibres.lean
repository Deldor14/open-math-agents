import Mathlib.Tactic

namespace ResidueFibres

theorem size_from_bit_and_pairs : ∀ a b : Fin 3,
    (a.val*(a.val+2))%3 = (b.val*(b.val+2))%3 →
    (a.val=0 ↔ b.val=0) → a=b := by decide

theorem folded_trace {R : Type*} [CommRing R] (p q u v : R) :
    2*(p^2*v+q^2*u) =
      ((p+q)^2-2*(p*q))*(u+v)-(p+q)*(p-q)*(u-v) := by ring

def pairs (s : List Nat) (d : Nat) : Nat :=
  (s.map fun x => (s.filter fun y => y == x+d).length).sum % 3

def triples (L : Nat) (s : List Nat) (j : Nat) : Nat :=
  (s.map fun x => (s.map fun y =>
    (s.filter fun z => ((x+y-2*z)+(2*z-(x+y))) == 2*L-j).length).sum).sum % 3

def sameShortData (L : Nat) (a b : List Nat) : Prop :=
  ((List.range L).map fun i => pairs a (i+1)) =
    ((List.range L).map fun i => pairs b (i+1)) ∧
  ((List.range (L/2)).map (triples L a)) = ((List.range (L/2)).map (triples L b))

def A : List Nat := [0,1,6,7,8,13,14,16,18]
def B : List Nat := [0,1,6,7,9,10,13,14,16,18]
def C : List Nat := [0,1,2,5,8,12,15,18,20,21]
def D : List Nat := [0,1,2,5,10,11,12,13,15,18,20,21]

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem even_diameter : sameShortData 18 A B ∧ A.length=9 ∧ B.length=10 ∧
    triples 18 A 9=2 ∧ triples 18 B 9=1 := by unfold sameShortData; decide

theorem parity_does_not_suffice : sameShortData 21 C D ∧ C.length=10 ∧ D.length=12 ∧
    triples 21 C 10=0 ∧ triples 21 D 10=2 := by unfold sameShortData; decide

theorem integer_norm_difference {R : Type*} [CommRing R] (p q u v : R) :
    p*q-u*v = p*((p+q)-(u+v))-(p-u)*(p-v) := by ring

theorem central_alternatives (s e : ℤ)
    (hs : -2 ≤ s ∧ s ≤ 2 ∧ s ≠ 0) (he : e=1 ∨ e= -1) (hm : 3 ∣ s-e) :
    (s=1 ∧ s-e=0) ∨ (s= -1 ∧ s-e=0) ∨
    (s=2 ∧ s-e=3) ∨ (s= -2 ∧ s-e= -3) := by omega

def exactPairs (s : List Nat) (k : Nat) : Nat :=
  (s.map fun x => (s.filter fun y => y == x+k).length).sum

theorem middle_pair_counts : exactPairs A 9 = 1 ∧ exactPairs B 9 = 4 ∧
    exactPairs C 11 = 1 ∧ exactPairs D 11 = 4 := by decide

#print axioms integer_norm_difference
#print axioms central_alternatives
#print axioms middle_pair_counts
#print axioms size_from_bit_and_pairs
#print axioms folded_trace
#print axioms even_diameter
#print axioms parity_does_not_suffice
end ResidueFibres
