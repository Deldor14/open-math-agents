import SieveResults
namespace IntervalSieve
open Finset Nat Filter SafeWindows

noncomputable def blocked (b X K L : ℕ) :=
  Icc (b+1) (b+X) \ (range L).biUnion (fun h => successful (fun i => h + S i) b X K)

theorem mem_blocked (n b X K L : ℕ) :
    n ∈ blocked b X K L ↔ b < n ∧ n ≤ b+X ∧
      ∀ h < L, ∀ k, 1 ≤ k → k ≤ K → ¬ (n+h+S k).Prime := by
  unfold blocked
  rw [Finset.mem_sdiff]
  simp only [successful,mem_biUnion,mem_range,mem_Icc,mem_filter,add_assoc]
  constructor
  · rintro ⟨⟨lo,hi⟩,no⟩
    exact ⟨lo,hi,fun h hh k lk uk hp => no ⟨h,hh,k,⟨lk,uk⟩,⟨lo,hi⟩,hp⟩⟩
  rintro ⟨lo,hi,no⟩
  exact ⟨⟨lo,hi⟩,fun ⟨h,hh,k,⟨lk,uk⟩,_,pr⟩ => no h hh k lk uk pr⟩

theorem blockBound {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ b K L : ℕ,
      ((X:ℝ)-(↑((blocked b X K L).card):ℝ))*Real.log X ≤ (2+ε)*(K:ℝ)*L*X := by
  filter_upwards [uniform hp,eventually_ge_atTop 2] with X all xp
  intro b K L
  let f := fun h => successful (fun i => h+S i) b X K
  let bad := (range L).biUnion f
  have sub : bad ⊆ Icc (b+1) (b+X) := by
    intro n hn
    obtain ⟨h,_,hs⟩ := mem_biUnion.mp hn
    obtain ⟨i,_,mem⟩ := mem_biUnion.mp hs
    exact (mem_filter.mp mem).1
  have size : (blocked b X K L).card+bad.card = X := by
    have e := card_sdiff_add_card_eq_card sub
    rw [Nat.card_Icc] at e
    simpa [blocked,bad,f,show b+X+1-(b+1)=X by omega] using e
  have diff : (X:ℝ)-(↑((blocked b X K L).card):ℝ) = bad.card := by
    have h : (↑((blocked b X K L).card):ℝ)+bad.card=X := by exact_mod_cast size
    linarith
  rw [diff]
  have lp : 0 < Real.log X := Real.log_pos (by exact_mod_cast xp)
  calc
    _ ≤ (∑ h ∈ range L, ((f h).card:ℝ))*Real.log X := by
      apply mul_le_mul_of_nonneg_right _ lp.le
      exact_mod_cast (Finset.card_biUnion_le (s:=range L) (t:=f))
    _ ≤ ∑ _h ∈ range L, (2+ε)*(K:ℝ)*X := by
      rw [sum_mul]
      exact sum_le_sum (fun h _ => all (fun i => h+S i) b K)
    _ = _ := by simp;ring

/-- Fixing the number of inputs and the number of tests is unnecessary.
A positive proportion survives even if both grow, subject to a product bound. -/
theorem proportion {ε c : ℝ} (hp : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ b K L : ℕ, (K:ℝ)*L ≤ c*Real.log X →
      (1-(2+ε)*c)*X ≤ (↑((blocked b X K L).card):ℝ) := by
  filter_upwards [blockBound hp,eventually_ge_atTop 2] with X bound xp
  intro b K L sz
  have lp : 0 < Real.log X := Real.log_pos (by exact_mod_cast xp)
  apply le_of_mul_le_mul_right _ lp
  linarith only [bound b K L,
    mul_le_mul_of_nonneg_left sz (by positivity : 0 ≤ (2+ε)*(X:ℝ))]

theorem halfLog {c : ℝ} (lt : c < 1/2) :
    ∀ᶠ X : ℕ in atTop, ∀ b K L : ℕ, (K:ℝ)*L ≤ c*Real.log X →
      ∃ n : ℕ, b < n ∧ n ≤ b+X ∧ ∀ h < L, ∀ k, 1 ≤ k → k ≤ K → ¬ (n+h+S k).Prime := by
  let ε := 1-2*c
  have hp : 0 < ε := by unfold ε;linarith
  have pos : 0 < 1-(2+ε)*c := by
    rw [show 1-(2+ε)*c=ε*(1-c) by unfold ε;ring]
    exact mul_pos hp (by linarith)
  filter_upwards [proportion (c:=c) hp,eventually_ge_atTop 1] with X many large
  intro b K L sz
  have up : 0 < (↑((blocked b X K L).card):ℝ) :=
    lt_of_lt_of_le (mul_pos pos (by positivity)) (many b K L sz)
  have non : 0 < (blocked b X K L).card := by exact_mod_cast up
  obtain ⟨n,mem⟩ := Finset.card_pos.mp non
  exact ⟨n,(mem_blocked n b X K L).mp mem⟩

end IntervalSieve
#print axioms IntervalSieve.proportion
#print axioms IntervalSieve.halfLog
