import Mathlib
namespace SevenLeading
def common (lo hi : ℕ) : Bool :=
  if hi=0 then false else
  (lo==hi && lo%10==7) || common (lo/10) (hi/10)
termination_by hi
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

theorem common_sound {lo hi z : ℕ} (a : lo≤z) (b : z≤hi)
    (test : common lo hi=true) : ∃ i : ℕ, z/10^i%10=7 := by
  induction hi using Nat.strong_induction_on generalizing lo z with
  | h hi ih =>
    rw [common] at test
    split at test
    · contradiction
    · rename_i hn
      rcases Bool.or_eq_true_iff.mp test with e|e
      · simp at e; exact ⟨0,by simp; omega⟩
      · obtain ⟨i,hit⟩ := ih (hi/10) (Nat.div_lt_self (by omega) (by decide))
          (Nat.div_le_div_right a) (Nat.div_le_div_right b) e
        exact ⟨i+1,by simpa only [pow_succ,Nat.div_div_eq_div_mul,Nat.mul_comm] using hit⟩

def hits (a : ℕ) : Bool :=
  (List.range 14).any fun e => common (a^(e+1)) ((a+1)^(e+1)-1)

/-- A successful prefix works for every possible tail, of every length. -/
theorem hits_sound {m d : ℕ} (test : hits (m/10^d)=true) :
    ∃ k i : ℕ, k ≤ 14 ∧ m^k/10^i%10=7 := by
  let s : ℕ := 10^d
  let a := m/s
  have sp : 0<s := pow_pos (by decide) _
  obtain ⟨e,he,h⟩ := List.any_eq_true.mp test
  let k := e+1
  have kp : k≠0 := Nat.succ_ne_zero _
  have top : m<(a+1)*s := (Nat.div_lt_iff_lt_mul sp).mp (Nat.lt_succ_self _)
  have st : 0<s^k := pow_pos sp _
  have left : a^k ≤ m^k/s^k := by
    apply (Nat.le_div_iff_mul_le st).mpr
    rw [←mul_pow]
    exact Nat.pow_le_pow_left (Nat.div_mul_le_self m s) _
  have right : m^k/s^k < (a+1)^k := by
    apply (Nat.div_lt_iff_lt_mul st).mpr
    rw [←mul_pow]
    exact Nat.pow_lt_pow_left top kp
  obtain ⟨i,hi⟩ := common_sound left (show m^k/s^k≤(a+1)^k-1 by omega) h
  exact ⟨k,d*k+i,by have := List.mem_range.mp he; dsimp [k]; omega,
      by simpa only [s,pow_add,pow_mul,Nat.div_div_eq_div_mul] using hi⟩

def surviving : ℕ → List ℕ
  | 0 => (List.range 10).filter fun a => a≠0 && !hits a
  | d+1 => ((surviving d).flatMap fun a => (List.range 10).map fun t => 10*a+t).filter fun a => !hits a
end SevenLeading
