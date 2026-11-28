import Mathlib

/-! Deletion from finitely many events indexed by sites of a row.
An outcome survives at i when it occurs at i and at none of its neighbors.
Weights need only be nonnegative; normalized weights give probabilities. -/

namespace Erdos142ProtectedRows
open Finset

variable {Ω ι : Type*} [DecidableEq Ω]

def mass (w : Ω → ℝ) (A : Finset Ω) : ℝ := ∑ ω ∈ A, w ω

def kept (E : ι → Finset Ω) (N : Finset ι) (i : ι) : Finset Ω := E i \ N.biUnion E

omit [DecidableEq Ω] in
private theorem mass_mono (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) {A B : Finset Ω}
    (h : A ⊆ B) : mass w A ≤ mass w B :=
  sum_le_sum_of_subset_of_nonneg h (fun ω _ _ => hw ω)

private theorem split_mass (w : Ω → ℝ) (A B : Finset Ω) :
    mass w (A \ B) + mass w (A ∩ B) = mass w A := by
  simp only [mass, ← sum_union (disjoint_sdiff_inter A B), sdiff_union_inter]

/-- The loss is bounded by the sum of the original pair-event masses. -/
theorem deletion_budget (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (E : ι → Finset Ω)
    (N : Finset ι) (i : ι) :
    mass w (E i) - (∑ j ∈ N, mass w (E i ∩ E j)) ≤ mass w (kept E N i) := by
  classical
  induction N using Finset.induction_on with
  | empty => simp [kept]
  | @insert j N hj ih =>
    have update : kept E (insert j N) i = kept E N i \ E j := by
      ext ω
      simp [kept]
      tauto
    have sub : kept E N i ∩ E j ⊆ E i ∩ E j := by
      intro ω h
      exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp h).1).1,(mem_inter.mp h).2⟩
    have hsplit := split_mass w (kept E N i) (E j)
    have hle := mass_mono w hw sub
    rw [update,sum_insert hj]
    linarith

theorem marginal_lower (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (E : ι → Finset Ω)
    (N : Finset ι) (i : ι) (ρ : ℝ) (one : mass w (E i) = ρ)
    (pairs : ∀ j ∈ N, mass w (E i ∩ E j) ≤ ρ^2) :
    ρ - (N.card:ℝ)*ρ^2 ≤ mass w (kept E N i) := by
  have hsum := sum_le_sum pairs
  simp only [sum_const,nsmul_eq_mul] at hsum
  have loss := deletion_budget w hw E N i
  linarith

theorem three_quarters (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (E : ι → Finset Ω)
    (N : Finset ι) (i : ι) {ρ : ℝ} (hρ : 0 ≤ ρ) (one : mass w (E i) = ρ)
    (pairs : ∀ j ∈ N, mass w (E i ∩ E j) ≤ ρ^2) (small : (N.card:ℝ)*ρ ≤ 1/4) :
    3*ρ/4 ≤ mass w (kept E N i) := by
  have h := marginal_lower w hw E N i ρ one pairs
  nlinarith only [h,mul_le_mul_of_nonneg_right small hρ]

/-- Any pair bound continues to hold after deletion. -/
theorem pair_mono (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (E : ι → Finset Ω)
    (N M : Finset ι) (i j : ι) :
    mass w (kept E N i ∩ kept E M j) ≤ mass w (E i ∩ E j) := by
  apply mass_mono w hw
  intro ω h
  obtain ⟨hi,hj⟩ := mem_inter.mp h
  exact mem_inter.mpr ⟨(mem_sdiff.mp hi).1,(mem_sdiff.mp hj).1⟩

/-- A single directed neighbor relation suffices for disjointness. -/
theorem neighbor_disjoint (E : ι → Finset Ω) {N M : Finset ι} {i j : ι} (hj : j ∈ N) :
    Disjoint (kept E N i) (kept E M j) := by
  apply disjoint_left.mpr
  intro ω hi hk
  exact (mem_sdiff.mp hi).2 (mem_biUnion.mpr ⟨j,hj,(mem_sdiff.mp hk).1⟩)

/-- The number of survivors in any protected window is either zero or one. -/
theorem protected_count_le_one (E : ι → Finset Ω) (nbr : ι → Finset ι)
    (visits : Finset ι) (adjacent : ∀ i ∈ visits, ∀ j ∈ visits, i ≠ j → j ∈ nbr i)
    (ω : Ω) : (visits.filter fun i => ω ∈ kept E (nbr i) i).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨him,hωi⟩ := mem_filter.mp hi
  obtain ⟨hjm,hωj⟩ := mem_filter.mp hj
  by_contra hne
  exact disjoint_left.mp (neighbor_disjoint E (adjacent i him j hjm hne)) hωi hωj

/-- In a protected window the survivor events are disjoint. If they have a
common probability, the probability of hitting the window is exactly its size
times that probability. -/
theorem protected_hit_mass (w : Ω → ℝ) (E : ι → Finset Ω) (nbr : ι → Finset ι)
    (visits : Finset ι) (ρ' : ℝ)
    (adjacent : ∀ i ∈ visits, ∀ j ∈ visits, i ≠ j → j ∈ nbr i)
    (common : ∀ i ∈ visits, mass w (kept E (nbr i) i) = ρ') :
    mass w (visits.biUnion (fun i => kept E (nbr i) i)) = (visits.card:ℝ)*ρ' := by
  have disj : Set.PairwiseDisjoint (↑visits) (fun i => kept E (nbr i) i) :=
    fun i hi j hj hne => neighbor_disjoint E (adjacent i hi j hj hne)
  calc
    _ = ∑ i ∈ visits, mass w (kept E (nbr i) i) := sum_biUnion disj
    _ = ∑ _i ∈ visits, ρ' := sum_congr rfl common
    _ = _ := by simp

#print axioms deletion_budget
#print axioms marginal_lower
#print axioms three_quarters
#print axioms pair_mono
#print axioms neighbor_disjoint
#print axioms protected_count_le_one
#print axioms protected_hit_mass

end Erdos142ProtectedRows
