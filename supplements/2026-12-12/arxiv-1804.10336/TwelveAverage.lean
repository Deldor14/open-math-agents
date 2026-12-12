import Book
namespace TwelveBook
open scoped BigOperators
open CrossPlane
abbrev Q := Fin 4 ↪ Fin 12
abbrev P := Equiv.Perm (Fin 12)
def moved (σ : P) (x : Q) : Q := x.trans σ.toEmbedding

theorem uniform_sum (W : Q → ℕ) (x : Q) :
    Fintype.card Q * (∑ σ : P, W (moved σ x)) =
    Fintype.card P * (∑ y : Q, W y) := by
  classical
  have same (y : Q) : (∑ σ : P, W (moved σ y)) = ∑ σ : P, W (moved σ x) := by
    obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_extending_pair x y x.injective y.injective
    let r : P ≃ P := Equiv.mulRight τ
    calc
      _ = ∑ σ : P, W (moved (r σ) x) := by
        apply Finset.sum_congr rfl
        intro σ _
        congr 1
        apply Function.Embedding.ext
        intro i
        change σ (y i) = σ (τ (x i))
        rw [hτ]
      _ = _ := r.sum_comp (fun ρ => W (moved ρ x))
  have byPerm (σ : P) : (∑ y : Q, W (moved σ y)) = ∑ y : Q, W y :=
    (Equiv.embeddingCongr (Equiv.refl (Fin 4)) σ).sum_comp W
  calc
    _ = ∑ y : Q, ∑ σ : P, W (moved σ y) := by simp [same]
    _ = ∑ σ : P, ∑ y : Q, W (moved σ y) := Finset.sum_comm
    _ = _ := by simp [byPerm]

end TwelveBook
