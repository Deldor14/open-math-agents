import Mathlib

namespace Erdos142ShiftedTernary

/-- Evaluate coefficients from least to most significant ternary place. -/
def base : List ℤ → ℤ
  | [] => 0
  | d :: ds => d+3*base ds

def small (ds : List ℤ) : Prop := ∀ d ∈ ds, -2 ≤ d ∧ d ≤ 2

/-- The possible difference coefficients of a binary midpoint test, allowing
    one further subtraction of a direction. -/
inductive Guard : List ℤ → Prop
  | nil : Guard []
  | step {d ds} : -2 ≤ d → d ≤ 2 → Guard ds → Guard (d::ds)
  | exceptional {d ds} : (d=3 ∨ d= -3) → small ds → Guard (d::ds)

private theorem small_zero {ds : List ℤ} (sm : small ds) (eq : base ds=0) :
    ∀ d ∈ ds, d=0 := by
  induction ds with
  | nil => simp
  | cons a ds ih =>
    have bound := sm a (by simp)
    change a+3*base ds=0 at eq
    have az : a=0 := by omega
    have tail := ih (fun d hd => sm d (by simp [hd])) (show base ds=0 by omega)
    simpa [az] using tail

private theorem zero_sum {ds : List ℤ} (hz : ∀ d ∈ ds, d=0) : ds.sum=0 := by
  induction ds with
  | nil => rfl
  | cons a ds ih =>
    have := hz a (by simp)
    have := ih (fun d hd => hz d (by simp [hd]))
    simp only [List.sum_cons]; omega

private theorem unit_sum {ds : List ℤ} (sm : small ds) :
    (base ds= -1 → -1 ≤ ds.sum) ∧ (base ds=1 → ds.sum ≤ 1) := by
  induction ds with
  | nil => simp [base]
  | cons a ds ih =>
    have digit := sm a (by simp)
    have st : small ds := fun d hd => sm d (by simp [hd])
    have t := ih st
    have z : base ds=0 → ds.sum=0 := fun he => zero_sum (small_zero st he)
    simp only [base,List.sum_cons]
    constructor <;> intro he <;> omega

private theorem guarded_zero {ds : List ℤ} (g : Guard ds) (e : base ds=0) (s : ds.sum=0) :
    ∀ d ∈ ds, d=0 := by
  induction g with
  | nil => simp
  | @step a ds lo hi g ih =>
    change a+3*base ds=0 at e
    simp only [List.sum_cons] at s
    have az : a=0 := by omega
    have tail := ih (by omega) (by omega)
    simpa [az] using tail
  | @exceptional a ds special st =>
    have t := unit_sum st
    change a+3*base ds=0 at e
    simp only [List.sum_cons] at s
    exfalso; omega

private theorem digit_range {ds : List ℤ} (g : Guard ds) : ∀ d ∈ ds, |d| ≤ 3 := by
  induction g with
  | nil => simp
  | @step a ds lo hi _ ih =>
    intro d hd
    rcases List.mem_cons.mp hd with eq|mem
    · subst d; exact abs_le.mpr ⟨by omega,hi.trans (by decide)⟩
    · exact ih _ mem
  | @exceptional a ds spec st =>
    intro d hd
    rcases List.mem_cons.mp hd with eq|mem
    · subst d; rcases spec with e|e <;> rw [e] <;> decide
    · have := st d mem; exact abs_le.mpr ⟨by omega,by omega⟩

private theorem magnitude {ds : List ℤ} (bound : ∀ a ∈ ds, |a| ≤ 3) :
    2*|base ds|+3 ≤ 3*3^ds.length := by
  induction ds with
  | nil => norm_num [base]
  | cons a ds ih =>
    have digit := bound a (by simp)
    have tail := ih (fun d hd => bound d (by simp [hd]))
    have triangle := abs_add_le a (3*base ds)
    rw [abs_mul] at triangle
    norm_num at triangle
    simp only [base,List.length_cons,pow_succ]
    linarith

/-- No nonzero guarded relation among 2*3^k+3^i for 0 ≤ i < k. -/
theorem shifted_relation {ds : List ℤ} (g : Guard ds)
    (rel : (2*3^ds.length)*ds.sum+base ds=0) : ∀ d ∈ ds, d=0 := by
  have bound := magnitude (digit_range g)
  let K : ℤ := 2*3^ds.length
  have kpos : 0 < K := by dsimp [K]; positivity
  have smallBase : |base ds| < K := by dsimp [K]; linarith
  change K*ds.sum+base ds=0 at rel
  have s : ds.sum=0 := by
    by_contra ne
    have val : 1 ≤ |ds.sum| := by
      have := abs_pos.mpr ne; omega
    have low := mul_le_mul_of_nonneg_left val kpos.le
    have eq : base ds = -(K*ds.sum) := by omega
    rw [eq,abs_neg,abs_mul,abs_of_pos kpos] at smallBase; linarith
  apply guarded_zero g _ s
  simp [s] at rel; exact rel

end Erdos142ShiftedTernary

#print axioms Erdos142ShiftedTernary.shifted_relation
