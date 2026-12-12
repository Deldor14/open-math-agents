import FixedGrid
import PowerSaving
import SequenceCount
namespace QuadraticHalf
open scoped Classical
open Finset Real OMA.S_oeis_a356756

theorem explicit_exceptions : ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 1≤N →
    ((exceptions N).card:ℝ) ≤ C*(N:ℝ)^((12288:ℝ)/12289) := by
  obtain ⟨T,grid⟩ := fixed_grid
  have h := interpolate 12288 T (by decide) 20 (by norm_num) grid
  simpa only [Nat.cast_ofNat,show 1-((12288:ℝ)+1)⁻¹=(12288:ℝ)/12289 by norm_num] using h

/-- Count actual terms of the upstream OEIS set below N. An exceptional set
of this size still allows infinitely many unlisted terms. -/
theorem oeis_count : ∃ C : ℝ, 0<C ∧ ∀ N : ℕ, 1≤N →
    (((range N).filter (·∈a356756Set)).card:ℝ) ≤ C*(N:ℝ)^((12288:ℝ)/12289) := by
  classical
  obtain ⟨C,hC,h⟩ := explicit_exceptions
  refine ⟨C+1,by linarith,?_⟩
  intro N hN
  have sub : (range N).filter (·∈a356756Set) ⊆ insert 1 (exceptions N) := by
    intro m hm
    obtain ⟨lt,hm⟩ := mem_filter.mp hm
    by_cases one : m=1
    · simp [one]
    · have hpos := hm.1
      exact mem_insert_of_mem (mem_filter.mpr ⟨lt,upstream_strict hm (by omega)⟩)
  have size := (card_le_card sub).trans (card_insert_le _ _)
  have cast : (((range N).filter (·∈a356756Set)).card:ℝ) ≤ (exceptions N).card+1 := by exact_mod_cast size
  have powpos := Real.one_le_rpow (by exact_mod_cast hN : 1≤(N:ℝ)) (by norm_num : 0≤(12288:ℝ)/12289)
  linarith only [cast,h N hN,powpos]
end QuadraticHalf
