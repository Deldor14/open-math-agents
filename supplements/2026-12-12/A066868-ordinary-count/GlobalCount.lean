import OrdinaryDichotomy
import FullDensity

namespace OrdinaryPrimeCounts
open Finset Filter Topology SafeDensity OMA.S_oeis_a066868
open scoped ENNReal Classical

theorem progression_count (a m : ℕ) (hm : 0 < m) :
    Tendsto (fun N => ENNReal.ofReal (norm (fun T => (solved a m T).card) N)) atTop
      (𝓝 (({k | Eligible a m k}.encard : ℝ≥0∞)/(m.totient : ℝ≥0∞))) := by
  rcases Set.finite_or_infinite {k | Eligible a m k} with h|h
  · have eq := finite_eligible a m hm h.toFinset (fun k => h.mem_toFinset)
    have pos : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
    simpa [← div_eq_mul_inv,h.encard_eq_coe_toFinset_card,ENNReal.ofReal_div_of_pos pos]
      using ENNReal.tendsto_ofReal eq
  have large : UnboundedIndices a m := by
    intro L
    by_contra! no
    apply h
    apply (Set.finite_Iic L).subset
    exact fun k hk => le_of_not_gt fun gt => no k gt hk
  rw [Set.encard_eq_top_iff.mpr h,ENat.toENNReal_top,ENNReal.top_div_of_ne_top
    (ENNReal.natCast_ne_top _)]
  exact ENNReal.tendsto_ofReal_atTop.comp (unbounded_eligible a m hm large)

theorem global_count :
    Tendsto (fun N => ENNReal.ofReal (norm (fun T => (solved 0 1 T).card) N)) atTop
      (𝓝 ((Set.ofPred IsSafePrime).encard : ℝ≥0∞)) := by
  rw [← tendsto_nhds_unique (full_density 0 1 one_pos) all_safe_density]
  exact progression_count 0 1 one_pos

end OrdinaryPrimeCounts
#print axioms OrdinaryPrimeCounts.global_count
#print axioms OrdinaryPrimeCounts.progression_count
