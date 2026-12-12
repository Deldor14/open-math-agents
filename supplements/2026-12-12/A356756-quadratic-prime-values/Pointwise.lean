import QuadraticRoots
import FiniteSieve
import Mathlib.Analysis.Complex.ExponentialBounds
namespace QuadraticHalf
open Finset Real

def countPrime (m : ℕ) := ((Icc 1 m).filter fun x => (x^2-x+m).Prime).card
noncomputable def localMass (m : ℕ) (T : Finset ℕ) : ℝ := ∑ q ∈ T, ((roots m q).card:ℝ)/q

lemma shift_count (m : ℕ) :
    countPrime m = ((range m).filter fun x => (x*(x+1)+m).Prime).card := by
  unfold countPrime
  refine card_nbij' (fun x : ℕ => x-1) (fun x => x+1) ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hl,pr⟩ := mem_filter.mp hx
    obtain ⟨one,top⟩ := mem_Icc.mp hl
    have e : (x-1)*(x-1+1)+m=x^2-x+m := by
      obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le one
      rw [show (1+z)^2=(1+z)*z+(1+z) by ring,Nat.add_sub_cancel]
      simp; ring
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (show x-1<m by omega),e ▸ pr⟩
  · intro x hx
    obtain ⟨hl,pr⟩ := mem_filter.mp hx
    have e : (x+1)^2-(x+1)+m=x*(x+1)+m := by
      rw [show (x+1)^2=x*(x+1)+(x+1) by ring,Nat.add_sub_cancel]
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨show 1≤x+1 by omega,show x+1≤m by have := mem_range.mp hl; omega⟩,e ▸ pr⟩
  · intro x hx; change x-1+1=x; have := (mem_Icc.mp (mem_filter.mp hx).1).1; omega
  · intro x _; change x+1-1=x; omega

lemma subset_survivors {m W : ℕ} (T : Finset ℕ) (hm : W<m) (pr : ∀ q∈T,q.Prime ∧ q≤W) :
    ((range m).filter fun x => (x*(x+1)+m).Prime) ⊆ A337121Sieve.survivors (roots m) T m := by
  intro x hx
  obtain ⟨lt,px⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨lt,?_⟩
  intro q hq h
  have pq := (pr q hq).1
  letI : Fact q.Prime := ⟨pq⟩
  have eq := (mem_filter.mp h).2
  rw [label_period,←ZMod.val_natCast q m] at eq
  have eq' := ZMod.val_injective q eq
  change -(x:ZMod q)*(x+1)=m at eq'
  have zero : ((x*(x+1)+m:ℕ):ZMod q) = 0 := by push_cast; linear_combination -eq'
  have he := (px.dvd_iff_eq pq.ne_one).mp ((ZMod.natCast_eq_zero_iff _ _).mp zero)
  have := (pr q hq).2
  omega

/-- Enough local roots force at most half the values to be prime. -/
theorem pointwise {m W : ℕ} (T : Finset ℕ) (hw : 1<W) (hm : W<m)
    (large : 8*W^48≤m) (pr : ∀ q∈T,q.Prime ∧ 5≤q ∧ q≤W)
    (mass : 3≤localMass m T) : 2*countPrime m≤m := by
  have ok (q) (hq : q∈T) := at_most_two m q (pr q hq).1
  have bound := A337121Sieve.interval_sieve (roots m) T hw
    (fun q hq => ⟨(pr q hq).1,(pr q hq).2.2⟩)
    (fun q hq => ⟨filter_subset _ _,by have := ok q hq; omega,
      by have := ok q hq; have := (pr q hq).2.1; omega,by have := ok q hq; have := (pr q hq).2.1; omega⟩) m
  have card := card_le_card (subset_survivors T hm (fun q hq => ⟨(pr q hq).1,(pr q hq).2.2⟩))
  rw [←shift_count] at card
  let a := fun q : ℕ => ((roots m q).card:ℝ)/q
  have prod : ∏ q ∈ T, (1-a q) ≤ Real.exp (-localMass m T) := by
    rw [localMass,←sum_neg_distrib,Real.exp_sum]
    apply prod_le_prod
    · intro q hq; have pos : 0 < (q:ℝ) := by exact_mod_cast (pr q hq).1.pos
      have h : ((roots m q).card:ℝ) ≤ q := by exact_mod_cast (show (roots m q).card≤q by have := ok q hq; have := (pr q hq).2.1; omega)
      exact sub_nonneg.mpr ((div_le_one pos).mpr h)
    · intro q hq; linarith only [Real.add_one_le_exp (-a q)]
  have l : Real.exp (-localMass m T) ≤ 1/8 := by
    rw [Real.exp_neg,←one_div]
    apply one_div_le_one_div_of_le (by norm_num : (0:ℝ)<8)
    calc (8:ℝ) ≤ Real.exp 1 ^ 3 := by nlinarith [Real.exp_one_gt_two, sq_nonneg (Real.exp 1 - 2), pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) Real.exp_one_gt_two.le 3]
         _ = Real.exp 3 := by rw [←Real.exp_nat_mul]; norm_num
         _ ≤ _ := Real.exp_le_exp.mpr mass
  have hcard : (countPrime m:ℝ) ≤ _ := Nat.cast_le.mpr card
  have hl : 8*(W:ℝ)^48≤m := by exact_mod_cast large
  dsimp [a] at prod
  have result : 2*(countPrime m:ℝ) ≤ m := by
    linarith only [hcard,bound,hl,mul_le_mul_of_nonneg_left (prod.trans l) (show 0≤2*(m:ℝ) by positivity)]
  exact_mod_cast result
end QuadraticHalf
