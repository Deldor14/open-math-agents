import OMAReductions.R_oeis_a391205_R1_H1_R3_H2_R1
import Mathlib
/-!
Both windows in A391205. At depth i the two expressions modulo 10^(i+1)
depend only on the current suffix, so a single witness discharges every
extension. Only suffixes passing both tests require children.
-/
namespace SevenWindows

def hit (c r Q : ℕ) : Bool :=
  (List.range 14).any fun k =>
    r^(k+1)/Q%10 == 7 || (k+1)*c^k*r/Q%10 == 7

def cover (c Q r : ℕ) : ℕ → Bool
  | 0 => false
  | n+1 => hit c r Q ||
      (List.range 10).all fun t => cover c (10*Q) (r+10*Q*t) n

private theorem eqDigit {x y i : ℕ} (h : x ≡ y [MOD 10*10^i]) :
    x/10^i%10 = y/10^i%10 := by
  rw [Nat.mul_comm 10] at h
  exact (Nat.mod_mul_right_div_self x (10^i) 10).symm.trans
    ((congrArg (· / 10^i) h).trans (Nat.mod_mul_right_div_self y (10^i) 10))

theorem sound {c x i r n : ℕ} (cong : x%(10*10^i)=r)
    (test : cover c (10^i) r n=true) :
    ∃ k j : ℕ, k<14 ∧ j < i+n ∧
      (x^(k+1)/10^j%10=7 ∨ (k+1)*c^k*x/10^j%10=7) := by
  induction n generalizing i r with
  | zero => simp [cover] at test
  | succ n ih =>
    rw [cover] at test
    rcases Bool.or_eq_true_iff.mp test with h|h
    · obtain ⟨k,hk,h⟩ := List.any_eq_true.mp h
      have eq : x ≡ r [MOD 10*10^i] := by simp [Nat.ModEq,←cong]
      refine ⟨k,i,List.mem_range.mp hk,by omega,?_⟩
      rcases Bool.or_eq_true_iff.mp h with e|e
      · exact .inl ((eqDigit (eq.pow (k+1))).trans (by simpa using e))
      · exact .inr ((eqDigit (eq.mul_left ((k+1)*c^k))).trans (by simpa using e))
    · let q := 10*10^i
      let t := x/q%10
      have ht : t<10 := Nat.mod_lt _ (by decide)
      have next := List.all_eq_true.mp h t (List.mem_range.mpr ht)
      have scale : 10^(i+1)=q := by simp [q,pow_succ,Nat.mul_comm]
      rw [show i+n.succ=i+1+n by omega]
      apply ih (i:=i+1) (r:=r+q*t)
      · rw [scale,Nat.mul_comm 10 q,Nat.mod_mul]; simp [q,t,cong]
      · simpa only [scale] using next

set_option maxHeartbeats 2000000 in
theorem one : ∀ r : Fin 10, r.val%2=1 → cover 1 1 r.val 8 = true := by decide +kernel

set_option maxHeartbeats 2000000 in
theorem two : ∀ r : Fin 10, r.val≠0 → cover 2 1 r.val 8 = true := by decide +kernel

theorem windows (c x : ℕ) (h : c=1 ∧ x%2=1 ∨ c=2 ∧ x%10≠0) :
    ∃ k j : ℕ, k<14 ∧ j<8 ∧
      (x^(k+1)/10^j%10=7 ∨ (k+1)*c^k*x/10^j%10=7) := by
  apply sound (i:=0) (n:=8) (r:=x%10) (by simp)
  have ht := Nat.mod_lt x (show 0<10 by decide)
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact one ⟨x%10,ht⟩ (by dsimp;omega)
  · exact two ⟨x%10,ht⟩ h

end SevenWindows

theorem OMA.solution : OMA.R_oeis_a391205_R1_H1_R3_H2_R1.H1 := fun c r h _ => SevenWindows.windows c r h
