import Minors
import Incidence
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Tactic.Linarith

/-! A determinant supported only on minors that use the specified edge.
Credit: @Deldor14 for MO 332294. -/
namespace Tiling
open Matrix Finset
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

private lemma count (e : E) (r : ℕ) :
    ((powersetCard r (univ : Finset E)).filter (fun S => e ∈ S)).card ≤
    (Fintype.card E - 1).choose (r - 1) := by
  let Q := powersetCard (r-1) (univ.erase e)
  have hc : Q.card = (Fintype.card E - 1).choose (r - 1) := by
    unfold Q
    rw [card_powersetCard,card_erase_of_mem (mem_univ e),card_univ]
  rw [← hc]
  apply card_le_card_of_injOn (fun S => S.erase e)
  · intro S h
    obtain ⟨hS,he⟩ := mem_filter.mp h
    exact mem_powersetCard.mpr ⟨erase_subset_erase e (subset_univ _),
      by rw [card_erase_of_mem he,(mem_powersetCard.mp hS).2]⟩
  · intro S hS T hT eq
    simpa [insert_erase (mem_filter.mp hS).2,insert_erase (mem_filter.mp hT).2]
      using congrArg (insert e) eq

private lemma unit_abs {x : ℤ} (h : x ∈ Set.range SignType.cast) : |x| ≤ 1 := by
  obtain ⟨s,rfl⟩ := h
  cases s <;> decide

def selectRow (D : Matrix E I ℤ) (o : I) (e : E) : Matrix I E ℤ :=
  of fun i j => if i = o then (if e = j then 1 else 0) else D j i

lemma transfer_bound (D : Matrix E I ℤ) (tu : D.IsTotallyUnimodular) (o : I) (e : E) :
    |(selectRow D o e * D).det| ≤
      (((Fintype.card E - 1).choose (Fintype.card I - 1)) : ℤ) := by
  let A := selectRow D o e
  have tau : A.IsTotallyUnimodular := by
    have H := (fromRows_one_isTotallyUnimodular_iff Dᵀ).mpr tu.transpose
    have eq : A = (fromRows Dᵀ (1 : Matrix E E ℤ)).submatrix
        (fun i => if i = o then Sum.inr e else Sum.inl i) id := by
      ext i j
      by_cases h : i = o <;> simp [h,A,selectRow,one_apply]
    rw [eq]
    exact H.submatrix _ _
  let P := powersetCard (Fintype.card I) (univ : Finset E)
  let Q := P.filter (fun S => e ∈ S)
  have eq : (A * D).det = ∑ S ∈ Q, (restricted A D S).det := by
    rw [byMinors]
    symm
    refine sum_subset (filter_subset _ _) ?_
    intro S hS hn
    have he : e ∉ S := fun he => hn (mem_filter.mpr ⟨hS,he⟩)
    apply det_eq_zero_of_row_eq_zero o
    intro j
    simp only [restricted,of_apply,selectRow,A]
    apply sum_eq_zero
    intro i hi
    simp [show e ≠ i by rintro rfl; contradiction]
  change |(A * D).det| ≤ _
  rw [eq]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _S ∈ Q, (1 : ℤ) := by
      apply sum_le_sum
      intro S hS
      obtain ⟨f,_,_,h⟩ := restrict_eq A D S (mem_powersetCard.mp (mem_filter.mp hS).1).2
      rw [h,abs_mul]
      have a := unit_abs ((isTotallyUnimodular_iff_fintype A).mp tau I id f)
      have b := unit_abs ((isTotallyUnimodular_iff_fintype D).mp tu I f id)
      exact (mul_le_mul a b (abs_nonneg _) zero_le_one).trans (by simp)
    _ = (Q.card : ℤ) := by simp
    _ ≤ _ := Int.ofNat_le.mpr (count e (Fintype.card I))

end Tiling
