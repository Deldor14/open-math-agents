import BlockCount
namespace DigitBlock
open Finset
/-- Each level appends a two-digit block. Computing only the tangent modulo
100 suffices even when the lower part has arbitrarily many digits. -/
def branches (T r : ℕ) : Finset ℕ :=
  (options (11*r^10%100) (r^11/T%100)).image (fun t => r+T*t)

def tree : ℕ → Finset ℕ
  | 0 => (range 100).filter fun r => r%2=1 ∧ r%10≠5 ∧ clear r ∧ clear (r^11%100)
  | d+1 => (tree d).biUnion (branches (100^(d+1)))

theorem levels_unit {r d : ℕ} (mem : r∈tree d) : r%2=1 ∧ r%10≠5 := by
  induction d generalizing r with
  | zero =>
    obtain ⟨_,u,v,_⟩ := mem_filter.mp mem; exact ⟨u,v⟩
  | succ d ih =>
    obtain ⟨s,hs,hr⟩ := mem_biUnion.mp mem
    obtain ⟨t,_,rfl⟩ := mem_image.mp hr
    obtain ⟨u,v⟩ := ih hs
    rw [show 100^(d+1)*t = 100*(100^d*t) by ring]; constructor <;> omega

set_option maxHeartbeats 0 in
theorem initial : (tree 0).card = 18 := by decide +kernel

theorem count (d : ℕ) : (tree d).card ≤ 18*73^d := by
  induction d with
  | zero => simp [initial]
  | succ d ih =>
    calc
      _ ≤ ∑ r ∈ tree d, (branches (100^(d+1)) r).card := card_biUnion_le
      _ ≤ ∑ _r ∈ tree d, 73 := by
        apply sum_le_sum; intro r hr
        have u := levels_unit hr
        exact card_image_le.trans (at_most u.1 u.2 _)
      _ ≤ 18*73^(d+1) := by simpa [sum_const,nsmul_eq_mul,pow_succ,Nat.mul_assoc]
          using Nat.mul_le_mul_right 73 ih
end DigitBlock
