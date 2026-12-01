import OddShellWitness

namespace OddShellFlanks
open OddShellWitness (large small)

def leftC : List Nat := [0, 2, 4, 6, 9, 10, 13, 16, 19, 20, 21, 22, 23, 25, 26, 27, 29, 30, 31, 32, 34, 35, 36, 38, 39, 42, 43, 44, 45, 46, 48, 49, 51, 52, 53, 54, 55, 56, 57, 62, 64, 69, 73, 75, 76, 77, 80, 84, 91, 93, 97, 100, 104, 106, 107, 108, 110, 111, 114, 116, 117, 122, 124, 125, 126, 130, 132, 137, 143, 146, 147, 150, 152, 156, 157, 159, 160, 161, 163, 168, 172, 175, 177, 179, 181]
def leftD : List Nat := [0, 2, 4, 6, 9, 13, 18, 20, 21, 22, 24, 25, 29, 31, 34, 35, 38, 44, 49, 51, 55, 56, 57, 59, 64, 65, 67, 70, 71, 73, 74, 75, 77, 81, 84, 88, 90, 97, 101, 104, 105, 106, 108, 112, 117, 119, 124, 125, 126, 127, 128, 129, 130, 132, 133, 135, 136, 137, 138, 139, 142, 143, 145, 146, 147, 149, 150, 151, 152, 154, 155, 156, 158, 159, 160, 161, 162, 165, 168, 171, 172, 175, 177, 179, 181]

-- Each component is indexed by the coefficient of q in the site position.
def reverseSites (s : List Nat) := s.map (369-·)
def layers (b : Bool) : List (List Nat) :=
  if b then [leftC,large,reverseSites leftD] else [leftD,small,reverseSites leftC]
def reflected (b : Bool) := (layers b).reverse.map reverseSites
def pack (xs : List Nat) (stride : Nat) :=
  xs.foldl (fun w i => w + 2^(18*stride*i)) 0
def c (xs : List (List Nat)) (j : Nat) (stride : Nat) := pack xs[j]! stride

def norms (b : Bool) (i : Nat) : Nat :=
  ((List.range (i+1)).map fun j =>
    if j<3 ∧ i-j<3 then c (layers b) j 1 * c (reflected b) (i-j) 1 else 0).sum

def oriented (xs ys : List (List Nat)) (i : Nat) : Nat :=
  ((List.range 3).map fun t => ((List.range 3).map fun j =>
    if (2 * t + j ≤ i) ∧ (i - 2 * t - j < 3) then c xs j 1 * c xs (i-2*t-j) 1 * c ys t 2 else 0).sum).sum
def folds (b : Bool) (i : Nat) :=
  oriented (layers b) (reflected b) i + oriented (reflected b) (layers b) i
def trit (w j : Nat) := (w >>> (18*j)) % 262144 % 5

def test (f : Bool → Nat → Nat) (i width : Nat) (skip : Nat → Bool) : Bool :=
  let v := f true i
  let w := f false i
  (List.range width).all fun j => skip j || trit v j == trit w j

theorem extractEq {f i width skip j} (h : test f i width skip=true)
    (hj : j<width) (hs : skip j=false) : trit (f true i) j = trit (f false i) j := by
  have hh := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  simpa only [hs,Bool.false_or,beq_iff_eq] using hh

set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 40000

theorem pairBlocks : (List.range 5).all (fun i =>
    test norms i 739 (fun j => i==2 && j==369)) = true := by decide
theorem fold0 : test folds 0 1477 (fun _ => false) = true := by decide
theorem fold1 : test folds 1 184 (fun _ => false) = true := by decide
theorem fold2 : test folds 2 3 (fun _ => false) = true := by decide
theorem next_values : trit (folds true 1) 184=4 ∧ trit (folds false 1) 184=0 := by decide

def contribution (f : Bool → Nat → Nat) (b : Bool) (width q k i : Nat) :=
  if q*i≤k ∧ k-q*i<width then trit (f b i) (k-q*i) else 0
def measured (f : Bool → Nat → Nat) (b : Bool) (width grades q k : Nat) :=
  (∑ i ∈ Finset.range grades, contribution f b width q k i)%5

private theorem same_sum (f : Bool → Nat → Nat) (w n q k : Nat)
    (h : ∀ i < n, contribution f true w q k i = contribution f false w q k i) :
    measured f true w n q k = measured f false w n q k := by
  apply congrArg (· % 5)
  exact Finset.sum_congr rfl fun i hi => h i (Finset.mem_range.mp hi)

theorem all_distances (q k : Nat) (hk : k<369+2*q) :
    measured norms true 739 5 q k = measured norms false 739 5 q k := by
  apply same_sum
  intro i hi
  unfold contribution
  split
  · rename_i h
    apply extractEq (List.all_eq_true.mp pairBlocks i (List.mem_range.mpr hi)) h.2
    by_cases h2 : i=2
    · subst i; simp; omega
    · simp [h2]
  · rfl

theorem all_short (q k : Nat) (hq : 182≤q) (hk : k<q+184) :
    measured folds true 1477 9 q k = measured folds false 1477 9 q k := by
  apply same_sum
  intro i hi
  unfold contribution
  split
  · rename_i h
    have h3 : i<3 := by
      by_contra! hge
      have hh := Nat.mul_le_mul_left q hge
      omega
    interval_cases i
    · exact extractEq fold0 h.2 rfl
    · apply extractEq fold1 _ rfl; omega
    · apply extractEq fold2 _ rfl; omega
  · rfl

private theorem final_contribution (q i : Nat) (hq : 182 ≤ q) :
    contribution folds true 1477 q (q+184) i =
    contribution folds false 1477 q (q+184) i + (if i=1 then 4 else 0) := by
  by_cases h1 : i=1
  · subst i
    simpa only [contribution, Nat.mul_one, Nat.le_add_right, Nat.add_sub_cancel_left,
      Nat.reduceLT, and_self, if_true, next_values.1,next_values.2, Nat.zero_add]
  · simp only [if_neg h1, Nat.add_zero]
    unfold contribution
    split
    · rename_i h
      have h3 : i<3 := by
        by_contra! hge
        have hh := Nat.mul_le_mul_left q hge
        omega
      interval_cases i
      · exact extractEq fold0 h.2 rfl
      · contradiction
      · apply extractEq fold2 _ rfl; omega
    · rfl

theorem all_next (q : Nat) (hq : 182≤q) :
    measured folds true 1477 9 q (q+184) =
    (measured folds false 1477 9 q (q+184) + 4)%5 := by
  unfold measured
  simp_rw [final_contribution q _ hq]
  rw [Finset.sum_add_distrib]
  simp [Nat.add_mod]

#print axioms all_next
#print axioms all_distances
#print axioms all_short
#print axioms next_values
end OddShellFlanks
