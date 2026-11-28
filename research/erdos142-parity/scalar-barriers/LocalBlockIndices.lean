import Mathlib

/-! Projecting an integer progression onto equal-length blocks with a fixed
integer phase. Euclidean division also covers negative coordinates and phases. -/

namespace Erdos142LocalBlocks

def block (phase L x : ℤ) : ℤ := (x-phase)/L

/-- The integral second difference of the block indices belongs to [-1,1]. -/
theorem block_defect {phase L x y z : ℤ} (hL : 0 < L) (ap : x+z=2*y) :
    -1 ≤ block phase L x + block phase L z - 2*block phase L y ∧
      block phase L x + block phase L z - 2*block phase L y ≤ 1 := by
  let d := block phase L x + block phase L z - 2*block phase L y
  change -1 ≤ d ∧ d ≤ 1
  have hx := Int.emod_nonneg (x-phase) hL.ne'
  have hy := Int.emod_nonneg (y-phase) hL.ne'
  have hz := Int.emod_nonneg (z-phase) hL.ne'
  have hx' := Int.emod_lt_of_pos (x-phase) hL
  have hy' := Int.emod_lt_of_pos (y-phase) hL
  have hz' := Int.emod_lt_of_pos (z-phase) hL
  have hid : L*d = 2*((y-phase)%L) - (x-phase)%L - (z-phase)%L := by
    dsimp [d,block]
    linear_combination Int.mul_ediv_add_emod (x-phase) L + Int.mul_ediv_add_emod (z-phase) L -
      2 * Int.mul_ediv_add_emod (y-phase) L + ap
  have hlo : -(2*L) < L*d := by omega
  have hhi : L*d < 2*L := by omega
  constructor
  · by_contra! h
    have hm := mul_le_mul_of_nonneg_left (show d ≤ -2 by omega) hL.le
    linarith only [hm,hlo]
  · by_contra! h
    have hm := mul_le_mul_of_nonneg_left (show 2 ≤ d by omega) hL.le
    linarith only [hm,hhi]

/-- Equality of the parities of the two endpoints suffices. -/
theorem block_midpoint {phase L x y z : ℤ} (hL : 0 < L) (ap : x+z=2*y)
    (parity : block phase L x % 2 = block phase L z % 2) :
    block phase L x + block phase L z = 2*block phase L y := by
  obtain ⟨h₁,h₂⟩ := block_defect (phase:=phase) hL ap
  omega

/-- On a finite sequence whose adjacent triples are progressions and whose
block indices have one parity, the block indices form an integer progression.
This includes lengths zero and one as well as progressions of step zero. -/
theorem block_progression {phase L : ℤ} (hL : 0 < L) (k : ℕ) (x : ℕ → ℤ)
    (ap : ∀ i, i+2 < k → x i+x (i+2)=2*x (i+1))
    (parity : ∀ i, i < k → block phase L (x i) % 2 = block phase L (x 0) % 2) :
    ∃ d : ℤ, ∀ i, i < k → block phase L (x i) = block phase L (x 0) + (i:ℤ)*d := by
  let a : ℕ → ℤ := fun i => block phase L (x i)
  have triple (i : ℕ) (hi : i+2 < k) : a i+a (i+2)=2*a (i+1) :=
    block_midpoint hL (ap i hi) ((parity i (by omega)).trans (parity (i+2) hi).symm)
  have step (i : ℕ) (hi : i+1 < k) : a (i+1)-a i=a 1-a 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have prev := ih (by omega)
      have change := triple i hi
      change a (i+2)-a (i+1)=a 1-a 0
      omega
  refine ⟨a 1-a 0, ?_⟩
  intro i hi
  change a i = a 0 + (i:ℤ)*(a 1-a 0)
  induction i with
  | zero => simp
  | succ i ih =>
    have prev := ih (by omega)
    have change := step i hi
    rw [Nat.cast_succ,add_mul,one_mul]
    omega

#print axioms block_defect
#print axioms block_midpoint
#print axioms block_progression

end Erdos142LocalBlocks
