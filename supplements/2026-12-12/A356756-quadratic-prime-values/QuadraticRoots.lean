import Mathlib.Algebra.Field.ZMod
import Block
import Mathlib.Tactic.LinearCombination
namespace QuadraticHalf
open Finset
def label (q x : ℕ) := (-(x : ZMod q)*((x : ZMod q)+1)).val
def roots (m q : ℕ) := (range q).filter fun x => label q x = m%q
def centered (q m : ℕ) : ℝ := ((roots m q).card:ℝ)-1

lemma roots_congr (m q : ℕ) : roots (m%q) q = roots m q := by simp [roots]
lemma label_period (x q : ℕ) : label q (x%q) = label q x := by simp [label]
lemma total (q : ℕ) (hq : 0<q) :
    ∑ m ∈ range q, (roots m q).card = q := by
  letI : NeZero q := ⟨hq.ne'⟩
  have E : ∀ m ∈ range q, (roots m q).card = ∑ x ∈ range q, if label q x=m then 1 else 0 := by
    intro m hm
    simp [roots,Nat.mod_eq_of_lt (mem_range.mp hm),sum_boole]
  rw [sum_congr rfl E,sum_comm]
  have h (x : ℕ) : label q x ∈ range q := mem_range.mpr (ZMod.val_lt _)
  simp [h]

lemma at_most_two (m q : ℕ) (hp : q.Prime) : (roots m q).card ≤ 2 := by
  classical
  letI : Fact q.Prime := ⟨hp⟩
  by_cases ne : (roots m q).Nonempty
  · obtain ⟨r,hr⟩ := ne
    obtain ⟨hlt,he⟩ := mem_filter.mp hr
    apply (card_le_card (t:={r, (-(r:ZMod q)-1).val}) ?_).trans card_le_two
    intro x hx
    obtain ⟨hxl,hv⟩ := mem_filter.mp hx
    have e := ZMod.val_injective q (hv.trans he.symm)
    change -(x:ZMod q)*(x+1) = -(r:ZMod q)*(r+1) at e
    have z : ((x:ZMod q)-r)*(x+r+1)=0 := by linear_combination -e
    rcases mul_eq_zero.mp z with eq|eq
    · have eq' := congrArg ZMod.val (sub_eq_zero.mp eq)
      simp [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hxl),Nat.mod_eq_of_lt (mem_range.mp hlt)] at eq'
      simp [eq']
    · have z' : (x:ZMod q) = -r-1 := by linear_combination eq
      have eq' := congrArg ZMod.val z'
      rw [ZMod.val_natCast,Nat.mod_eq_of_lt (mem_range.mp hxl)] at eq'
      simp [eq']
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

lemma mean_zero (q : ℕ) (hq : q.Prime) : ∑ m ∈ range q, centered q m = 0 := by
  have h : (∑ m ∈ range q, ((roots m q).card:ℝ))=q := by exact_mod_cast total q hq.pos
  simp [centered,sum_sub_distrib,h]
lemma centered_bound (q m : ℕ) (hq : q.Prime) : |centered q m| ≤ 1 := by
  have h : ((roots m q).card:ℝ) ≤ 2 := by exact_mod_cast at_most_two m q hq
  rw [abs_le]; dsimp [centered]; constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (roots m q).card]
end QuadraticHalf
