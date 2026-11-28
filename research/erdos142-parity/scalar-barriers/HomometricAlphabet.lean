import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Multiset.ZeroCons
import Mathlib.Tactic

/-! Freeness of the sum alphabet of a separated pair of digit sets.
Four-term sums of the weights distinguish multisets, with repetitions. -/

namespace Erdos142HomometricAlphabet

private def labels {α : Type*} (a b c d : α) : Multiset α :=
  a ::ₘ b ::ₘ c ::ₘ d ::ₘ 0

/-- Equality of four weight sums determines the four labels up to permutation. -/
def FourUnique {m : ℕ} (u : Fin m → ℤ) : Prop :=
  ∀ a b c d e f g h,
    u a+u b+u c+u d=u e+u f+u g+u h → labels a b c d=labels e f g h

/-- The letter consists of E_i = L*u(i)+i and F_j = L*u(j). -/
def letter {m : ℕ} (u : Fin m → ℤ) (L : ℤ) (i j : Fin m) : ℤ :=
  L * u i + (i.val : ℤ) + L * u j

def alphabet {m : ℕ} (u : Fin m → ℤ) (L : ℤ) : Set ℤ :=
  {z | ∃ i j, z=letter u L i j}

private theorem separate {L A B r s : ℤ}
    (hr : 0≤r) (hr' : r<L) (hs : 0≤s) (hs' : s<L) (eq : A*L+r=B*L+s) :
    A=B ∧ r=s := by
  have hL : 0≤L := by omega
  have h : A=B := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with low | high
    · have gap := mul_le_mul_of_nonneg_right (show A+1≤B by omega) hL
      nlinarith
    · have gap := mul_le_mul_of_nonneg_right (show B+1≤A by omega) hL
      nlinarith
  exact ⟨h,by simpa [h] using eq⟩

/-- The entire sum alphabet is free of nonconstant integer three-progressions. -/
theorem alphabet_free {m : ℕ} (u : Fin m → ℤ) (uniqueness : FourUnique u)
    (L : ℤ) (spacing : 2*(m:ℤ)<L) : ThreeAPFree (alphabet u L) := by
  rintro _ ⟨i,j,rfl⟩ _ ⟨v,w,rfl⟩ _ ⟨k,l,rfl⟩ ap
  have separated :
      (u i+u k+u j+u l)*L+((i.val : ℤ)+k.val) =
      (u v+u v+u w+u w)*L+((v.val : ℤ)+v.val) := by
    dsimp only [letter] at ap
    linear_combination ap
  obtain ⟨hi,lo⟩ := separate (by positivity) (by omega) (by positivity) (by omega) separated
  have same := uniqueness _ _ _ _ _ _ _ _ hi
  have endpoints (a : Fin m) (ha : a ∈ labels i k j l) : a=v ∨ a=w := by
    rw [same] at ha
    simpa [labels] using ha
  have left := endpoints i (by simp [labels])
  have right := endpoints k (by simp [labels])
  have first : i=v ∧ k=v := by
    rcases left with h|h <;> rcases right with g|g <;>
      constructor <;> apply Fin.ext <;> omega
  obtain ⟨rfl,rfl⟩ := first
  have tail : j ::ₘ l ::ₘ 0 = w ::ₘ w ::ₘ 0 :=
    (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp same)
  have hj : j=w := by
    have mem : j∈j ::ₘ l ::ₘ (0 : Multiset (Fin m)) := by simp
    rw [tail] at mem
    simpa using mem
  rw [hj]

#print axioms alphabet_free
end Erdos142HomometricAlphabet
