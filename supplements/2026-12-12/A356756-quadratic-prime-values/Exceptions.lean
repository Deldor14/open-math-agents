import Variance
import Pointwise
import Band
namespace QuadraticHalf
open Finset
def exceptions (N : ℕ) := (range N).filter fun m => m < 2*countPrime m
noncomputable def signal (q m : ℕ) : ℝ := if q.Prime then centered q m else 0
lemma signal_bound (q m : ℕ) : |signal q m| ≤ 1 := by
  by_cases hp : q.Prime <;> simp [signal,hp,centered_bound q m]
lemma excess_eq (m : ℕ) (T : Finset ℕ) (pr : ∀ q ∈ T, q.Prime) :
    fluct signal T m = localMass m T - harmonic T := by
  rw [fluct,localMass,harmonic,←sum_sub_distrib]
  apply sum_congr rfl
  intro q hq
  simp only [signal,if_pos (pr q hq),centered,roots_congr,sub_div]

theorem finite_exception_bound (N t W : ℕ) (ht : 4≤t) (hw : t≤W)
    (mass : 5 ≤ harmonic (primesBetween t W)) :
    ((exceptions N).card:ℝ) ≤ 8*(W:ℝ)^48 +
      (N:ℝ)*harmonic (primesBetween t W)/t + 2*(W:ℝ)^2 := by
  classical
  let T := primesBetween t W
  let U := (range N).filter fun m => 1 ≤ (fluct signal T m)^2
  have info {q} (hq : q∈T) := mem_filter.mp hq
  have pr : ∀ q∈T,q.Prime := fun q hq => (info hq).2
  have sizes : ∀ q∈T, t<q ∧ q≤W := fun q hq => mem_Ioc.mp (info hq).1
  have small : W < 8*W^48 := by
    have := Nat.pow_le_pow_right (by omega : 0<W) (by decide : 1≤48)
    simp only [pow_one] at this; omega
  have sub : exceptions N ⊆ range (8*W^48) ∪ U := by
    intro m hm
    obtain ⟨hl,hm⟩ := mem_filter.mp hm
    by_cases tiny : m<8*W^48
    · exact mem_union_left _ (mem_range.mpr tiny)
    have low : localMass m T < 3 := by
      by_contra! h
      have := pointwise T (show 1 < W by omega) (show W < m by omega) (le_of_not_gt tiny)
        (fun q hq => ⟨pr q hq,by have := (sizes q hq).1; omega,(sizes q hq).2⟩) h
      omega
    apply mem_union_right
    apply mem_filter.mpr
    refine ⟨hl,?_⟩
    rw [excess_eq m T pr]
    change 5≤harmonic T at mass
    nlinarith [sq_nonneg (localMass m T - harmonic T + 1)]
  have ucount : (U.card:ℝ) ≤ ∑ m ∈ range N, (fluct signal T m)^2 := by
    calc
      _ = ∑ _m ∈ U,(1:ℝ) := by simp
      _ ≤ ∑ m ∈ U,(fluct signal T m)^2 := sum_le_sum fun m hm => (mem_filter.mp hm).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  have var := variance signal T N pr signal_bound (fun q hq => by
    simpa [signal,pr q hq] using mean_zero q (pr q hq))
  have diag : ∑ q ∈ T, 1/(q:ℝ)^2 ≤ harmonic T/t := by
    rw [harmonic,div_eq_mul_inv,sum_mul]
    apply sum_le_sum
    intro q hq
    have qp : (0:ℝ)<q := by exact_mod_cast (pr q hq).pos
    have tp : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
    have le : (t:ℝ)≤q := by exact_mod_cast (sizes q hq).1.le
    rw [←div_eq_mul_inv,div_div]
    exact one_div_le_one_div_of_le (mul_pos qp tp) (by nlinarith)
  have size : T.card ≤ W := by
    apply (card_le_card (t:=Ioc 0 W) ?_).trans (by simp)
    exact fun q hq => mem_Ioc.mpr ⟨(pr q hq).pos,(sizes q hq).2⟩
  have c := (card_le_card sub).trans (card_union_le _ _)
  rw [card_range] at c
  have cast : ((exceptions N).card:ℝ) ≤ 8*(W:ℝ)^48+U.card := by exact_mod_cast c
  have err := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) T.card) (Nat.cast_le.mpr size : (T.card:ℝ)≤W) 2
  change ((exceptions N).card:ℝ) ≤ 8*(W:ℝ)^48+(N:ℝ)*harmonic T/t+2*(W:ℝ)^2
  linarith only [cast,ucount,var,mul_le_mul_of_nonneg_left diag (Nat.cast_nonneg (α:=ℝ) N),err, mul_div_assoc (N:ℝ) (harmonic T) t]
end QuadraticHalf
