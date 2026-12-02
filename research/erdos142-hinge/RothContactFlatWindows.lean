import RothDyadicContactGaps

open Finset Erdos142ContactCount Erdos142DyadicContactGaps

namespace Erdos142ContactFlatWindows

noncomputable def excess (n : ℕ) : ℝ := height n*rothNumberNat n-n

private theorem rank_pos (n : ℕ) (hn : 0 < n) : (0:ℝ) < rothNumberNat n := by
  have f : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  have one : 1 ≤ rothNumberNat n := by
    apply f.le_rothNumberNat
    · intro x hx; simp only [mem_singleton] at hx; omega
    · simp
  exact_mod_cast (show 0 < rothNumberNat n by omega)

private theorem mono_height : Monotone height :=
  monotone_nat_of_le_succ (fun _ => le_max_left _ _)

private theorem at_height (n : ℕ) : (n:ℝ)/rothNumberNat n ≤ height n := by
  cases n with
  | zero => simp [height]
  | succ i => exact le_max_right _ _

private theorem height_max {n : ℕ} {u : ℝ} (pos : 0 ≤ u)
    (each : ∀ i : ℕ, 0 < i → i ≤ n → (i:ℝ)/rothNumberNat i ≤ u) : height n ≤ u := by
  induction n with
  | zero => exact pos
  | succ i ih =>
    exact max_le (ih (fun j hj ji => each j hj (by omega))) (each _ (by omega) le_rfl)

theorem excess_nonneg {n : ℕ} (hn : 0 < n) : 0 ≤ excess n := by
  unfold excess
  exact sub_nonneg.mpr ((div_le_iff₀ (rank_pos _ hn)).mp (at_height n))

/-- The benchmark inequalities can be tested using only the actual
running height and the current rank. -/
theorem near_iff {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n) :
    Near a n ↔ excess n * rothNumberNat n ≤ a*n := by
  let r : ℝ := rothNumberNat n
  have rp : 0 < r := rank_pos n hn
  have den : 0 < r^2 := sq_pos_of_pos rp
  let u := (n:ℝ)*(r+a)/r^2
  have key : (height n ≤ u) ↔ excess n*r ≤ a*n := by
    dsimp [u,excess,r] at *
    rw [le_div_iff₀ den]
    constructor <;> intro h <;> nlinarith only [h]
  constructor
  · intro test
    apply key.mp
    apply height_max (show 0 ≤ u by dsimp [u]; positivity)
    intro i hi le
    apply (div_le_div_iff₀ (rank_pos i hi) den).mpr
    simpa [r] using test i hi le
  · intro test i hi le
    have cmp := ((at_height i).trans (mono_height le)).trans (key.mpr test)
    simpa [u,r] using (div_le_div_iff₀ (rank_pos i hi) den).mp cmp

theorem contact_iff_zero {n : ℕ} (hn : 0 < n) : Contact n ↔ excess n = 0 := by
  have rp := rank_pos n hn
  constructor
  · intro hit
    exact sub_eq_zero.mpr ((eq_div_iff rp.ne').mp hit.2)
  · intro zero
    exact ⟨hn,(eq_div_iff rp.ne').mpr (sub_eq_zero.mp zero)⟩

/-- Few certified sites force nearly flat ranks, including the tail. -/
theorem inverse_rank {a : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) {M B : ℕ}
    (hm : 0 < M) (mb : M ≤ B) (pos : 0 ≤ charge a M) :
    charge a M*((rothNumberNat B:ℝ)-rothNumberNat M-rothNumberNat (certified a M B))
      ≤ certified a M B := by
  obtain ⟨g,fg,good,charged⟩ := tail_charge ha hm mb
  have h := rothNumberNat_add_le (B-g) g
  rw [show B-g+g=B by omega] at h
  have v : (rothNumberNat B:ℝ) ≤ rothNumberNat (B-g)+rothNumberNat (certified a M B) := by
    exact_mod_cast h.trans (Nat.add_le_add_left (rothNumberNat.mono good) _)
  have sub : (rothNumberNat B:ℝ)-rothNumberNat M-rothNumberNat (certified a M B)
      ≤ (rothNumberNat (B-g):ℝ)-rothNumberNat M := by linarith only [v]
  linarith only [mul_le_mul_of_nonneg_left sub pos,charged,Nat.cast_nonneg g (α:=ℝ)]

noncomputable def adjusted (a r : ℝ) : ℝ := r^2/(r+a)

noncomputable def remaining (a : ℝ) (n : ℕ) : ℝ :=
  max 0 (height n*adjusted a (rothNumberNat n)-n)

theorem adjusted_increment {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (xy : x ≤ y) :
    0 ≤ adjusted a y-adjusted a x ∧ adjusted a y-adjusted a x ≤ y-x := by
  have xp : 0 < x+a := by linarith
  have yp : 0 < y+a := by linarith
  have den := mul_pos xp yp
  have sz : a^2 ≤ (x+a)*(y+a) := by
    nlinarith only [mul_nonneg hx.le (hx.le.trans xy),mul_nonneg hx.le ha,
      mul_nonneg (hx.le.trans xy) ha]
  have unit := (div_le_one den).mpr sz
  have positive : 0 ≤ a^2/((x+a)*(y+a)) := by positivity
  have form : adjusted a y-adjusted a x = (y-x)*(1-a^2/((x+a)*(y+a))) := by
    unfold adjusted
    field_simp [xp.ne',yp.ne']
    ring
  rw [form]
  constructor
  · exact mul_nonneg (sub_nonneg.mpr xy) (by linarith)
  · nlinarith only [mul_nonneg (sub_nonneg.mpr xy) positive]

theorem near_threshold {a : ℝ} (ha : 0 ≤ a) {n : ℕ} (hn : 0 < n) :
    Near a n ↔ height n*adjusted a (rothNumberNat n) ≤ n := by
  have rp := rank_pos _ hn
  have den : 0 < (rothNumberNat n:ℝ)+a := by linarith
  rw [near_iff ha hn]
  unfold excess adjusted
  rw [← mul_div_assoc,div_le_iff₀ den]
  constructor <;> intro h <;> nlinarith only [h]

/-- Every integer strictly inside the predicted prefix is certified, at any
window width. Rank changes can only add to this initial prediction. -/
theorem predicted_site {a : ℝ} (ha : 0 ≤ a) {M n : ℕ} (hm : 0 < M) (mn : M < n)
    (inside : (n:ℝ) < M+remaining a M) : ¬Near a n := by
  let x : ℝ := rothNumberNat M
  let y : ℝ := rothNumberNat n
  have rp : 0 < x := rank_pos _ hm
  have mon : x ≤ y := by dsimp [x,y]; exact_mod_cast rothNumberNat.mono mn.le
  have adj : adjusted a x ≤ adjusted a y := sub_nonneg.mp (adjusted_increment ha rp mon).1
  have pos : 0 ≤ adjusted a x := by unfold adjusted; positivity
  have ht : 0 ≤ height M := by
    exact (show 0 ≤ (M:ℝ)/rothNumberNat M by positivity).trans (at_height M)
  have big := mul_le_mul (mono_height mn.le) adj pos (ht.trans (mono_height mn.le))
  intro near
  have small := (near_threshold ha (by omega)).mp near
  change height n * adjusted a y ≤ n at small
  by_cases raw : 0 ≤ height M*adjusted a x-M
  · change (n:ℝ) < M+max 0 (height M*adjusted a x-M) at inside
    rw [max_eq_right raw] at inside
    linarith only [inside,big,small]
  · change (n:ℝ) < M+max 0 (height M*adjusted a x-M) at inside
    rw [max_eq_left (le_of_not_ge raw),add_zero] at inside
    exact (not_lt_of_ge (by exact_mod_cast mn.le)) inside

/-- Each additional rank unit can create at most one running height's
worth of further certified sites, uniformly in the tolerance parameter. -/
theorem adjusted_balance {a : ℝ} (ha : 0 ≤ a) {M B T : ℕ}
    (hm : 0 < M) (mb : M ≤ B) (bt : B ≤ T) :
    (certified a M B:ℝ)+remaining a B ≤ remaining a M+
      height T*(rothNumberNat B-rothNumberNat M : ℝ) := by
  classical
  induction B, mb using Nat.le_induction with
  | base => simp [certified]
  | succ b hu ih =>
    have prev := ih ((Nat.le_succ b).trans bt)
    have interval : Ioc M (b+1) = insert (b+1) (Ioc M b) := by ext n; simp; omega
    have fresh : b+1 ∉ (Ioc M b).filter (fun n => ¬Near a n) := by simp
    have mono : (rothNumberNat b:ℝ) ≤ rothNumberNat (b+1) := by exact_mod_cast rothNumberNat.mono (Nat.le_succ b)
    have hb : 0 ≤ height b := by
      exact (show 0 ≤ (b:ℝ)/rothNumberNat b by positivity).trans (at_height b)
    have hbt := mono_height ((Nat.le_succ b).trans bt)
    by_cases test : Near a (b+1)
    · have stay : certified a M (b+1)=certified a M b := by
        simp [certified,interval,filter_insert,test]
      have empty : remaining a (b+1)=0 := max_eq_left (sub_nonpos.mpr
        ((near_threshold ha (by omega)).mp test))
      rw [stay,empty]
      have rem : 0 ≤ remaining a b := le_max_left _ _
      nlinarith only [prev,rem,
        mul_nonneg (hb.trans hbt) (sub_nonneg.mpr mono)]
    · have plus : certified a M (b+1)=certified a M b+1 := by
        simp [certified,interval,filter_insert,test,fresh]
      have nh : ¬Contact (b+1) := fun c => test (near_of_contact ha c)
      have same : height (b+1)=height b := by
        rw [height,max_eq_left]
        by_contra! h
        exact nh ⟨by omega,max_eq_right h.le⟩
      have raw := lt_of_not_ge (fun h => test ((near_threshold ha (by omega)).mpr h))
      have val : remaining a (b+1) = height b*adjusted a (rothNumberNat (b+1))-(b+1:ℕ) := by
        unfold remaining
        rw [max_eq_right (sub_nonneg.mpr raw.le),same]
      have delta := (adjusted_increment ha (rank_pos b (by omega)) mono).2
      have pay := mul_le_mul_of_nonneg_left delta hb
      have endpay := mul_le_mul_of_nonneg_right hbt (sub_nonneg.mpr mono)
      have start : height b*adjusted a (rothNumberNat b)-b ≤ remaining a b := le_max_right _ _
      rw [plus,Nat.cast_add,Nat.cast_one,val]
      push_cast
      nlinarith only [prev,pay,endpay,start]

end Erdos142ContactFlatWindows
#print axioms Erdos142ContactFlatWindows.near_iff
#print axioms Erdos142ContactFlatWindows.inverse_rank
#print axioms Erdos142ContactFlatWindows.predicted_site
#print axioms Erdos142ContactFlatWindows.adjusted_balance
