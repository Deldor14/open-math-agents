import FormalConjectures.GreensOpenProblems.«49»
import Mathlib

/-! A popular subset in a small affine subspace suffices for the
polynomial Freiman–Ruzsa theorem. First use Ruzsa's covering lemma to
cover the entire set, then replace the subspace by one of cardinality
at most that of the original set. See Gowers, Green, Manners and Tao,
“On a conjecture of Marton” (Ann. of Math. 201, 2025). -/
namespace OMA.R_Green49_green_49_R1
open Finset
open scoped Pointwise

/-- A polynomial fraction of a set with small doubling lies in one
coset of a subspace whose size is at most polynomially larger. -/
def H1 : Prop :=
  ∀ n (A : Finset (𝔽₂ n)), A.Nonempty → ∀ K : ℝ, 1 ≤ K →
    ((A+A).card : ℝ) ≤ K*A.card →
    ∃ (W : Submodule (ZMod 2) (𝔽₂ n)) (B : Finset (𝔽₂ n)),
      B.Nonempty ∧ B ⊆ A ∧ ((B-B : Finset _) : Set (𝔽₂ n)) ⊆ W ∧
      (A.card : ℝ) ≤ K^12*B.card ∧ (Nat.card W : ℝ) ≤ K^11*A.card

/-- Cover the entire set by translates of the subspace of a popular
coset, preserving the polynomial loss. -/
def H2 : Prop :=
  ∀ n (A B : Finset (𝔽₂ n)) (W : Submodule (ZMod 2) (𝔽₂ n)) (K : ℝ), 1 ≤ K →
    ((A+A).card : ℝ) ≤ K*A.card → B.Nonempty → B ⊆ A →
    ((B-B : Finset _) : Set (𝔽₂ n)) ⊆ W → (A.card : ℝ) ≤ K^12*B.card →
    ∃ F : Finset (𝔽₂ n), (F.card : ℝ) ≤ K^13 ∧ (A : Set (𝔽₂ n)) ⊆ F + W

/-- A cover by cosets of an oversized subspace refines to a cover by
cosets of a subspace whose cardinality is at most that of the given set. -/
def H3 : Prop :=
  ∀ n (A F : Finset (𝔽₂ n)) (W : Submodule (ZMod 2) (𝔽₂ n)) (K : ℝ),
    A.Nonempty → 1 ≤ K → (F.card : ℝ) ≤ K^13 → (Nat.card W : ℝ) ≤ K^11*A.card →
    (A : Set (𝔽₂ n)) ⊆ F + W →
    ∃ (V : Submodule (ZMod 2) (𝔽₂ n)) (T : Finset (𝔽₂ n)),
      Nat.card V ≤ A.card ∧ (T.card : ℝ) ≤ 2*K^24 ∧ (A : Set (𝔽₂ n)) ⊆ T + V

theorem main : H1 → H2 → H3 → type_of% @Green49.green_49 := by
  intro concentrate cover shrink
  refine ⟨(24 : ℕ),by norm_num,?_⟩
  intro n A ne K k1 doubling
  obtain ⟨W,B,bne,ba,sub,large,small⟩ := concentrate n A ne K k1 doubling
  obtain ⟨F,count,cov⟩ := cover n A B W K k1 doubling bne ba sub large
  obtain ⟨V,T,vsz,tsz,done⟩ := shrink n A F W K ne k1 count small cov
  exact ⟨V,T,vsz,by simpa using tsz,done⟩

end OMA.R_Green49_green_49_R1
