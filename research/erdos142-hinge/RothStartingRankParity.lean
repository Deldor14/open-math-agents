import RothCriticalDefectWindow

open Finset Erdos142DyadicContactGaps

namespace Erdos142StartingRankParity

/-- A near-record before one discounted mean spacing elapses has the same
integer rank as the left endpoint. -/
theorem rank_stays {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) {M s : ℕ} (hm : 0 < M)
    (ms : M ≤ s) (near : Near a s)
    (room : ((s:ℝ)-M)*rothNumberNat M < (1-a)*M) :
    rothNumberNat s=rothNumberNat M := by
  apply le_antisymm _ (rothNumberNat.mono ms)
  by_contra! h
  let r : ℝ := rothNumberNat s
  let u : ℝ := rothNumberNat M
  have cmp := near M hm ms
  change (M:ℝ)*r^2 ≤ s*(r+a)*u at cmp
  change ((s:ℝ)-M)*u < (1-a)*M at room
  have jump : u+1 ≤ r := by dsimp [u,r]; exact_mod_cast h
  have rp : 0 < r+a := by linarith only [jump,ha.1,show 0 ≤ u from Nat.cast_nonneg _]
  have low := mul_le_mul_of_nonneg_left jump (Nat.cast_nonneg M (α:=ℝ))
  have gap : (s:ℝ)*u < M*(r-a) := by linarith only [room,low]
  nlinarith only [cmp,mul_lt_mul_of_pos_right gap rp,
    mul_nonneg (Nat.cast_nonneg M (α:=ℝ)) (sq_nonneg a)]

/-- Preserve the parity of the initial rank at the first near-record.
An odd initial rank covers every fixed allowance a<1 at the critical dilation. -/
theorem critical {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) {M k d : ℕ} (hm : 3 ≤ M)
    (budget : (3*(k:ℝ)+2*d+4)*rothNumberNat M ≤
      (2+((rothNumberNat M%2:ℕ):ℝ)-3*a)*M) :
    k ≤ certified a M (3*M/2-d) := by
  let u := rothNumberNat M
  let q : ℝ := 2+((u%2:ℕ):ℝ)-3*a
  have fr : ThreeAPFree (↑({0,1} : Finset ℕ) : Set ℕ) := threeAPFree_iff_eq_right.mpr (by decide)
  have large : 2 ≤ u := by
    apply fr.le_rothNumberNat _ _ (by decide)
    intro x hx; simp at hx; omega
  have up : (0:ℝ) < u := by exact_mod_cast (show 0 < u by omega)
  have mp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  have p1 : ((u%2:ℕ):ℝ) ≤ 1 := by exact_mod_cast (show u%2 ≤ 1 by omega)
  have qtop : q ≤ 3*(1-a) := by dsimp [q]; linarith only [p1]
  change (3*(k:ℝ)+2*d+4)*u ≤ q*M at budget
  have qpos : 0 ≤ q := by
    by_contra! neg
    have low : 0 ≤ (3*(k:ℝ)+2*d+4)*u := by positivity
    linarith only [low,budget,mul_neg_of_neg_of_pos neg mp]
  have ku : (k:ℝ)*u < (1-a)*M := by
    nlinarith only [budget,mul_le_mul_of_nonneg_right qtop mp.le,up,
      mul_nonneg (Nat.cast_nonneg d (α:=ℝ)) up.le]
  have qrank : q ≤ u := by
    have par : 2+u%2 ≤ u := by omega
    have par' : 2+((u%2:ℕ):ℝ) ≤ u := by exact_mod_cast par
    dsimp [q]; linarith only [par',ha.1]
  have short : M+k ≤ 3*M/2-d := by
    have c := budget.trans (mul_le_mul_of_nonneg_right qrank mp.le)
    have len : 3*(k:ℝ)+2*d+4 ≤ M := by
      apply le_of_mul_le_mul_right _ up
      linarith only [c]
    have nlen : 3*k+2*d+4 ≤ M := by exact_mod_cast len
    omega
  apply Erdos142CriticalRecordWindow.first_then_run short
  intro s ms sk ns h j sh jk
  have ep : (s:ℝ)-M ≤ k := by
    have : (s:ℝ) ≤ (M:ℝ)+k := by exact_mod_cast sk
    linarith only [this]
  have rs := rank_stays ha (by omega : 0 < M) ms.le ns ((mul_le_mul_of_nonneg_right ep up.le).trans_lt ku)
  change rothNumberNat s=u at rs
  let H : ℝ := (s:ℝ)*(u+a)/(u:ℝ)^2
  have eq : H*(u:ℝ)^2=(s:ℝ)*(u+a) := by dsimp [H]; field_simp [up.ne']
  have hp : 0 < H := by
    dsimp [H]; exact div_pos (mul_pos (by exact_mod_cast (show 0 < s by omega)) (by linarith only [up,ha.1])) (sq_pos_of_pos up)
  have ml : (M:ℝ) ≤ H*u := by
    have cmp := ns M (by omega) ms.le
    rw [rs] at cmp
    change (M:ℝ)*(u:ℝ)^2 ≤ s*(u+a)*u at cmp
    rw [←eq] at cmp
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos up)
    linarith only [cmp]
  have cost : 3*(k:ℝ)+2*d+4 ≤ q*H := by
    apply le_of_mul_le_mul_right _ up
    nlinarith only [budget,mul_le_mul_of_nonneg_left ml qpos]
  have init : H*(rothNumberNat s:ℝ)^2=s*(rothNumberNat s+a) := by rwa [rs]
  obtain ⟨t,st,prev,inc,bound⟩ := Erdos142CriticalDefectWindow.first_jump_unit (by omega : 2 ≤ s) ha ns init hp
  rw [rs] at bound prev inc
  change 2*(t:ℝ)+q*H ≤ 3*s+4 at bound
  have end_le : 2*t+3*k+2*d+4 ≤ 3*s+4 := by
    have ar : 2*(t:ℝ)+3*k+2*d+4 ≤ 3*s+4 := by linarith only [bound,cost]
    exact_mod_cast ar
  have jsmall : (j:ℝ) ≤ k := by exact_mod_cast (show j ≤ k by omega)
  have mt : (M:ℝ) ≤ ((t-1:ℕ):ℝ) := by exact_mod_cast (show M ≤ t-1 by omega)
  have jr := ((mul_le_mul_of_nonneg_right jsmall up.le).trans_lt ku).trans_le
    (mul_le_mul_of_nonneg_left mt (sub_nonneg.mpr ha.2))
  exact ⟨t,st,by omega,Erdos142CriticalDefectWindow.jump_run ha (by omega) prev inc jr⟩


open Asymptotics Filter in
/-- There are arbitrarily late windows with arbitrarily many certified
lengths at every strict allowance below one. -/
theorem arbitrarily_late {a : ℝ} (ha : 0 ≤ a ∧ a < 1) (k start : ℕ) :
    ∃ M ≥ start, rothNumberNat M%2=1 ∧ k ≤ certified a M (3*M/2) := by
  let c : ℝ := 3*(k:ℝ)+4
  have cp : 0 < c := by dsimp [c]; positivity
  have tol : 0 < 3*(1-a)/c := div_pos (mul_pos (by norm_num) (sub_pos.mpr ha.2)) cp
  have roth := rothNumberNat_isLittleO_id
  simp only [isLittleO_iff, eventually_atTop, RCLike.norm_natCast] at roth
  obtain ⟨t,ht⟩ := roth tol
  let target := 2*(t+start+3)+1
  have exp (j : ℕ) : j ≤ 2^j := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have nonzero : 0 < (2:ℕ)^j := by positivity
      omega
  have fr : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  have one : 1 ≤ rothNumberNat 1 := fr.le_rothNumberNat {0} (by decide) (by decide)
  have ex : ∃ n, target ≤ rothNumberNat n := by
    refine ⟨3^target*1,(exp target).trans ?_⟩
    have lower : 2^target ≤ 2^target*rothNumberNat 1 := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2^target) one
    exact lower.trans (Erdos142ContactDilations.ternary target 1)
  let M := Nat.find ex
  have ge : target ≤ rothNumberNat M := Nat.find_spec ex
  have target_le := ge.trans (rothNumberNat_le M)
  have hm : 3 ≤ M := by dsimp [target] at target_le; omega
  have early : rothNumberNat (M-1) < target := not_le.mp (Nat.find_min ex (show M-1 < M by omega))
  have delta := rothNumberNat_add_le (M-1) 1
  rw [show M-1+1=M by omega] at delta
  have small := rothNumberNat_le 1
  have value : rothNumberNat M=target := by omega
  have parity : rothNumberNat M%2=1 := by rw [value]; dsimp [target]; omega
  refine ⟨M,by dsimp [target] at target_le; omega,parity,?_⟩
  have density := ht M (by dsimp [target] at target_le; omega)
  have budget : c*(rothNumberNat M:ℝ) ≤ 3*(1-a)*M := by
    have rhs : 3*(1-a)/c*M = (3*(1-a)*M)/c := by ring
    rw [rhs] at density
    have h := (le_div_iff₀ cp).mp density
    linarith only [h]
  apply critical (a:=a) ⟨ha.1,ha.2.le⟩ (d:=0) hm
  rw [parity]
  dsimp [c] at budget
  push_cast
  linarith only [budget]

#print axioms arbitrarily_late
#print axioms rank_stays
#print axioms critical
end Erdos142StartingRankParity
