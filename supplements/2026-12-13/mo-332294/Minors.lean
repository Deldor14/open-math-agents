import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Basic

/-!
Cauchy–Binet with support control. The sum groups multilinear terms by
their image. Repeated rows vanish, avoiding any choice of ordering for a minor.
Credit: @Deldor14 for MO 332294.
-/
open Matrix Finset
namespace Tiling
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]
  (A : Matrix I E ℤ) (B : Matrix E I ℤ)

def restricted (S : Finset E) : Matrix I I ℤ :=
  of fun i j => ∑ e ∈ S, A i e * B e j

private def term (f : I → E) : ℤ :=
  (∏ i, A i (f i)) * (B.submatrix f id).det

omit [Fintype E] [DecidableEq E] in
private lemma expand (S : Finset E) :
    (restricted A B S).det =
      ∑ f ∈ Fintype.piFinset (fun _ : I => S), term A B f := by
  let g := fun (i : I) (e : E) (j : I) => A i e * B e j
  have eq : restricted A B S = of (fun i => ∑ e ∈ S, g i e) := by
    ext i j
    simp [restricted,g,Finset.sum_apply]
  rw [eq]
  refine ((detRowAlternating : (I → ℤ) [⋀^I]→ₗ[ℤ] ℤ).toMultilinearMap.map_sum_finset
    (α := fun _ => E) g (fun _ => S)).trans ?_
  apply sum_congr rfl
  exact fun f _ => det_mul_column (fun i => A i (f i)) (B.submatrix f id)

omit [Fintype E] [DecidableEq E] in
private lemma vanishes (f : I → E) (hf : ¬ Function.Injective f) : term A B f = 0 := by
  unfold Function.Injective at hf
  push Not at hf
  obtain ⟨i,j,h,ne⟩ := hf
  have z : (B.submatrix f id).det = 0 :=
    det_zero_of_row_eq ne (by ext k; simp [h])
  simp [term,z]

theorem byMinors : (A * B).det =
    ∑ S ∈ powersetCard (Fintype.card I) (univ : Finset E), (restricted A B S).det := by
  let P := powersetCard (Fintype.card I) (univ : Finset E)
  have ex (S : Finset E) : (restricted A B S).det =
      ∑ f : I → E, if (∀ i, f i ∈ S) then term A B f else 0 := by
    rw [expand, ← sum_filter]
    congr 1
    ext f
    simp [Fintype.mem_piFinset]
  have u : A * B = restricted A B univ := by ext; simp [mul_apply,restricted]
  rw [u,ex]
  simp_rw [ex]
  rw [sum_comm (s := P)]
  apply sum_congr rfl
  intro f _
  by_cases hf : Function.Injective f
  · have c : (univ.image f).card = Fintype.card I := by rw [card_image_of_injective _ hf,card_univ]
    rw [sum_eq_single_of_mem (univ.image f) (mem_powersetCard.mpr ⟨subset_univ _,c⟩)]
    · simp [show ∀ i, f i ∈ univ.image f from fun i => mem_image_of_mem f (mem_univ i)]
    · intro S hS ne
      apply if_neg
      intro h
      exact ne (eq_of_subset_of_card_le (image_subset_iff.mpr fun i _ => h i)
        (by rw [(mem_powersetCard.mp hS).2,c])).symm
  · simp [vanishes A B f hf]

omit [Fintype E] [DecidableEq E] in
lemma restrict_eq (S : Finset E) (h : S.card = Fintype.card I) :
    ∃ f : I → E, Function.Injective f ∧ (∀ i, f i ∈ S) ∧
      (restricted A B S).det = (A.submatrix id f).det * (B.submatrix f id).det := by
  let e : I ≃ S := Fintype.equivOfCardEq (by rw [Fintype.card_coe,h])
  let f := fun i => (e i).val
  refine ⟨f, Subtype.val_injective.comp e.injective, fun i => (e i).property, ?_⟩
  rw [← det_mul]
  congr 1
  ext i j
  simp only [restricted,of_apply,mul_apply,submatrix_apply,id_eq]
  rw [sum_subtype S (p := fun x => x ∈ S) (fun _ => Iff.rfl)]
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

end Tiling
