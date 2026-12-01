import OddShellFlanks

namespace OddShellZero
open OddShellFlanks

def raw (w j : Nat) := (w >>> (18*j)) % 262144
def band (i start len : Nat) : Bool :=
  let v := folds true i
  let w := folds false i
  (List.range len).all fun j => raw v (start+j) == raw w (start+j)
theorem inside {i start len j} (h : band i start len=true) (lo : start≤j) (hi : j<start+len) :
    raw (folds true i) j = raw (folds false i) j := by
  have hh := List.all_eq_true.mp h (j-start) (List.mem_range.mpr (by omega))
  simpa only [Nat.add_sub_of_le lo, beq_iff_eq] using hh

set_option exponentiation.threshold 40000
set_option maxHeartbeats 1500000
set_option maxRecDepth 100000

theorem band2 : band 2 1472 5=true := by decide
theorem band3 : band 3 1105 372=true := by decide
theorem band5 : band 5 0 372=true := by decide
theorem band6 : band 6 0 5=true := by decide
theorem middle : raw (folds true 4) 738 = raw (folds false 4) 738 + 730 := by decide

def piece (b : Bool) (q i : Nat) : Nat :=
  let k := 738+4*q
  if q*i≤k ∧ k-q*i<1477 then raw (folds b i) (k-q*i) else 0
def twiceZero (b : Bool) (q : Nat) := ∑ i ∈ Finset.range 9, piece b q i

private theorem eq_piece (q i : Nat) (hq : 367≤q) :
    piece true q i = piece false q i + (if i=4 then 730 else 0) := by
  by_cases hc : i=4
  · subst i
    simpa only [piece,Nat.mul_comm q 4,Nat.le_add_left, Nat.add_sub_cancel,
      Nat.reduceLT, and_self, if_true] using middle
  · simp only [if_neg hc, Nat.add_zero]
    simp only [piece]
    split
    · rename_i h
      have hb : i≤6 := by
        by_contra! hge
        have hh := Nat.mul_le_mul_left q hge
        omega
      interval_cases i <;> try simp only [Nat.mul_zero, Nat.mul_one, Nat.sub_zero] at *
      · omega
      · omega
      · apply inside band2 <;> omega
      · apply inside band3 <;> omega
      · contradiction
      · apply inside band5 <;> omega
      · apply inside band6 <;> omega
    · rfl

theorem difference (q : Nat) (hq : 367≤q) :
    twiceZero true q = twiceZero false q + 730 := by
  unfold twiceZero
  simp_rw [eq_piece q _ hq]
  rw [Finset.sum_add_distrib]
  simp

theorem last_exception :
    twiceZero true 366 % 5 ≠ twiceZero false 366 % 5 := by decide

/-- The two orientations count the same signed-zero bin twice. -/
theorem ordered_zero_gap (q : Nat) (hq : 367 ≤ q) :
    twiceZero true q / 2 = twiceZero false q / 2 + 365 := by
  have h := difference q hq
  omega

theorem ordered_zero_mod_five (q : Nat) (hq : 367 ≤ q) :
    (twiceZero true q / 2) % 5 = (twiceZero false q / 2) % 5 := by
  rw [ordered_zero_gap q hq]
  omega

#print axioms ordered_zero_gap
#print axioms ordered_zero_mod_five
#print axioms difference
#print axioms last_exception
end OddShellZero
