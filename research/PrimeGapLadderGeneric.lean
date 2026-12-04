import OMAReductions.R_oeis_a246780_R2
namespace LadderGeneric
variable (A : ℕ → ℕ)
variable (row : ∀ i : ℕ, i<5049 → A i < A (i+1) ∧ (A (i+1)).Prime ∧ 2*(A (i+1)-A i)*(Nat.clog 2 (A (i+1))+1)≤1024+i)
variable (anchor : Nat.nth Nat.Prime 1023=A 0) (firstPrime : (A 0).Prime) (endpoint : A 5049=396833)
include row anchor in
private theorem ranks (i : ℕ) (le : i≤5049) : Nat.nth Nat.Prime (1023+i) ≤ A i := by
  induction i with
  | zero => exact anchor.le
  | succ i ih =>
    obtain ⟨inc,pr,_⟩ := row i (by omega)
    have prev := ih (by omega)
    by_contra! h
    have small := Nat.le_nth_of_lt_nth_succ (k:=1023+i) h pr
    omega

/- The full finite middle range uses only 5,050 prime landmarks. Each landmark
contributes a prime-rank lower bound and limits the gap to the next landmark. -/
include row anchor firstPrime endpoint in
theorem middle (n : ℕ) (hn : 1024≤ n) :
  let p := Nat.nth Nat.Prime (n-1)
  let q := Nat.nth Nat.Prime n
  q≤396833 → 2*(q-p)*(Nat.clog 2 q+1)≤ n := by
  intro p q cap
  have first : A 0< q := by
    rw [←anchor]
    exact Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  have last := endpoint
  have existsi : ∃ k : ℕ, k≤5049 ∧ q≤ A k := ⟨5049,le_rfl,by omega⟩
  let k := Nat.find existsi
  have spec : k≤5049 ∧ q≤ A k := Nat.find_spec existsi
  have kp : k≠0 := by intro h;rw [h] at spec;omega
  let i := k-1
  have ik : i+1=k := by dsimp [i];omega
  have lt : A i< q := by
    by_contra! h
    have hmin : k≤ i := Nat.find_min' existsi ⟨by omega,h⟩
    omega
  have primeI : (A i).Prime := by
    cases eq : i with
    | zero => exact firstPrime
    | succ j => exact (row j (by omega)).2.1
  have rsmall := ranks A row anchor i (by omega)
  have idx : 1023+i< n := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp (rsmall.trans_lt lt)
  have lo : A i≤ p := Nat.le_nth_of_lt_nth_succ (k:=n-1)
    (by simpa only [show n-1+1=n by omega] using lt) primeI
  have upper : q ≤ A (i+1) := by rw [ik]; exact spec.2
  have ceil : Nat.clog 2 q+1≤ Nat.clog 2 (A (i+1))+1 := Nat.add_le_add_right (Nat.clog_mono_right 2 upper) _
  have gap : q-p≤ A (i+1)-A i := by omega
  have pay := (row i (by omega)).2.2
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left 2 gap) ceil).trans (pay.trans (by omega))


#print axioms middle
end LadderGeneric
