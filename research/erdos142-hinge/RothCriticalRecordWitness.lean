import RothCriticalDefectWindow

open Finset
namespace Erdos142CriticalRecordWitness

/-- Two smaller rank queries or the first rank jump after M produce one
explicit comparison for an entire interval and every represented defect. -/
theorem certificate {M l h d : ℕ} (hm : 3 ≤ M) (width : 0 < l)
    (budget : (5*l+3*h+2*d+2)*rothNumberNat M ≤ (2+rothNumberNat M%2)*M) :
    ∃ x i c, M ≤ x ∧ x+l ≤ 3*M/2-d ∧ 0 < i ∧ i ≤ x+1 ∧ c ≤ rothNumberNat (x+1) ∧
      (c=rothNumberNat M ∨ c=rothNumberNat M+1) ∧ (x+l+h)*rothNumberNat i < i*c := by
  classical
  let r := rothNumberNat M
  have large : 2 ≤ r := by
    have fr : ThreeAPFree (↑({0,1} : Finset ℕ) : Set ℕ) := threeAPFree_iff_eq_right.mpr (by decide)
    apply fr.le_rothNumberNat _ _ (by decide)
    intro x hx; simp at hx; omega
  have hr : 0 < r := by omega
  let S := M+l+h
  let B := 3*M/2-d
  let u := r/2
  let v := r-1-u
  let cut (j : ℕ) := j*S/r+1
  have ranks : u+v+1=r := by dsimp [v,u]; omega
  have parity : 2*u+r%2=r := by dsimp [u]; omega
  have vu : v ≤ u := by dsimp [v,u]; omega
  change (5*l+3*h+2*d+2)*r ≤ (2+r%2)*M at budget
  have cheap : (5*l+3*h+2*d+2)*r ≤ 3*M := budget.trans (Nat.mul_le_mul_right M (by omega))
  have small : (l+h)*r < M := by
    nlinarith only [cheap,Nat.mul_pos width hr,Nat.zero_le (d*r),hr]
  have sum : l+h < M := by
    have low := Nat.mul_le_mul_left (l+h) (show 1 ≤ r by omega)
    omega
  have initial : M+l ≤ B := by
    -- This comparison alone costs up to 3M, so retain the parity at rank two.
    by_cases two : r=2
    · simp [two] at budget
      dsimp [B]; omega
    · have h₃ := Nat.mul_le_mul_left (5*l+3*h+2*d+2) (show 3 ≤ r by omega)
      dsimp [B]; omega
  have in_range (j : ℕ) (ju : j ≤ u) : cut j ≤ M := by
    have split : 2*j ≤ r := by omega
    have side := Nat.mul_le_mul_right S split
    have lesser : S < 2*M := by dsimp [S]; omega
    have strict := Nat.mul_lt_mul_of_pos_left lesser hr
    have divlt : j*S/r < M := (Nat.div_lt_iff_lt_mul hr).mpr (by nlinarith only [side,strict])
    exact divlt
  have base_witness (j : ℕ) (ju : j ≤ u) (bad : S*rothNumberNat (cut j) < cut j*r) :
      ∃ x i c, M ≤ x ∧ x+l ≤ B ∧ 0 < i ∧ i ≤ x+1 ∧ c ≤ rothNumberNat (x+1) ∧
        (c=r ∨ c=r+1) ∧ (x+l+h)*rothNumberNat i < i*c :=
    ⟨M,cut j,r,le_rfl,initial,Nat.zero_lt_succ _,(in_range j ju).trans (Nat.le_succ M),
      rothNumberNat.mono (Nat.le_succ M),Or.inl rfl,bad⟩
  by_cases first : S*rothNumberNat (cut u) < cut u*r
  · exact base_witness u le_rfl first
  by_cases second : S*rothNumberNat (cut v) < cut v*r
  · exact base_witness v vu second
  have price (j : ℕ) (pass : cut j*r ≤ S*rothNumberNat (cut j)) :
      j < rothNumberNat (cut j) ∧ r*cut j ≤ j*S+r := by
    have parts := Nat.mod_add_div (j*S) r
    have rem := Nat.mod_lt (j*S) hr
    have low : j*S < r*cut j := by change j*S < r*(j*S/r+1); rw [Nat.mul_add r,Nat.mul_one]; omega
    rw [Nat.mul_comm (cut j) r] at pass
    have strict := low.trans_le pass
    rw [Nat.mul_comm j S] at strict
    exact ⟨Nat.lt_of_mul_lt_mul_left strict,by change r*(j*S/r+1) ≤ j*S+r; rw [Nat.mul_add r,Nat.mul_one]; omega⟩
  have hi := price u (not_lt.mp first)
  have lo := price v (not_lt.mp second)
  let N := 2*cut u+cut v-1
  have len : N+1=2*cut u+cut v := by
    have : 0 < cut v := Nat.zero_lt_succ _
    dsimp [N]; omega
  have order : cut v ≤ cut u := Nat.add_le_add_right
    (Nat.div_le_div_right (Nat.mul_le_mul_right _ vu)) _
  have glue := Erdos142Growth.glue (cut u) (cut v) N (Nat.zero_lt_succ _) order len.ge
  have fresh : r < rothNumberNat N := by omega
  let ex : ∃ n, r < rothNumberNat n := ⟨N,fresh⟩
  let t := Nat.find ex
  have jump : r < rothNumberNat t := Nat.find_spec ex
  have mt : M < t := by by_contra! no; exact (not_lt_of_ge (rothNumberNat.mono no)) jump
  have prev := le_antisymm (not_lt.mp (Nat.find_min ex (show t-1 < t by omega)))
    (rothNumberNat.mono (show M ≤ t-1 by omega))
  have tN := Nat.find_min' ex fresh
  change t ≤ N at tN
  have dt : 2*t*r+(2+r%2)*S ≤ (3*S+4)*r := by
    nlinarith only [hi.2,lo.2,Nat.mul_le_mul_right r tN,congrArg (fun z : ℕ => z*r) len,
      congrArg (fun z : ℕ => z*S) ranks, congrArg (fun z : ℕ => z*S) parity]
  have deadline : 2*t+2*l+2*d ≤ 3*M+2 := by
    apply Nat.le_of_mul_le_mul_right _ hr
    have sx := Nat.mul_le_mul_left (2+r%2) (show M ≤ S by dsimp [S]; omega)
    dsimp [S] at dt sx
    nlinarith only [dt,budget,sx]
  refine ⟨t-1,t-1,r+1,by omega,by omega,by omega,by omega,?_,Or.inr rfl,?_⟩
  · rwa [show t-1+1=t by omega]
  · rw [prev]
    rw [Nat.mul_add,Nat.mul_one,show t-1+l+h=t-1+(l+h) by omega,Nat.add_mul]
    omega

/-- One rank comparison certifies all lengths and all sufficiently large
progression-free subsets in its window. -/
theorem use_certificate {x i c l h : ℕ} (hi : 0 < i) (ix : i ≤ x+1)
    (rc : c ≤ rothNumberNat (x+1)) (cmp : (x+l+h)*rothNumberNat i < i*c)
    {n : ℕ} (win : n ∈ Ioc x (x+l)) :
    ¬Erdos142ContactCount.Contact n ∧ ∀ A : Finset ℕ, A ⊆ range n →
    ThreeAPFree (↑A : Set ℕ) → c ≤ A.card → ∀ j, 0 < j → j ≤ h+1 →
    ∃ p ∈ A, ∃ q ∈ A, ∃ z ∈ A, p ≠ q ∧ q ≠ z ∧ p ≠ z ∧ |(p:ℤ)+z-2*q|=(j:ℤ) := by
  obtain ⟨left,right⟩ := mem_Ioc.mp win
  have in_ : i ≤ n := by omega
  constructor
  · intro hit
    have low := Erdos142JointContacts.actual_record hit i hi in_
    have rk := Nat.mul_le_mul_left i (rc.trans (rothNumberNat.mono left))
    have cap := Nat.mul_le_mul_right (rothNumberNat i) (show n ≤ x+l+h by omega)
    omega
  · intro A fit free card j pj top
    apply Erdos142AllDefectContraction.forced_defect (by omega) pj hi (by omega) A fit free
    exact (Nat.mul_le_mul_right _ (show n-1+j ≤ x+l+h by omega)).trans_lt
      (cmp.trans_le (Nat.mul_le_mul_left i card))

#print axioms certificate
#print axioms use_certificate
end Erdos142CriticalRecordWitness
