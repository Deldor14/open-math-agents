import HomometricAlphabet

/-! Classification of three-term progressions in a difference alphabet with
arbitrary integer labels. The high digits have unique four-sums with repetitions.
The separation assumption holds whenever the base exceeds twice the label diameter. -/

namespace Erdos142LabeledHomometry
open Erdos142HomometricAlphabet

private def pair {α : Type*} (a b : α) : Multiset α := a ::ₘ b ::ₘ 0

private theorem pair_eq {α : Type*} {i k j l : α} (h : pair i k = pair j l) :
    (i=j ∧ k=l) ∨ (i=l ∧ k=j) := by
  have hi : i=j ∨ i=l := by
    have hi : i ∈ pair i k := by simp [pair]
    rw [h] at hi
    simpa [pair] using hi
  rcases hi with rfl | rfl
  · left
    simpa [pair] using h
  · right
    rw [show pair j i = pair i j from Multiset.cons_swap j i 0] at h
    simpa [pair] using h

private theorem four_labels {α : Type*} {i j b c k l : α}
    (h : pair i k + pair c c = pair j l + pair b b) :
    (i=b ∧ k=b ∧ j=c ∧ l=c) ∨ (b=c ∧ ((i=j ∧ k=l) ∨ (i=l ∧ k=j))) := by
  classical
  by_cases hbc : b=c
  · subst b
    exact Or.inr ⟨rfl,pair_eq (add_right_cancel h)⟩
  · have hh := congrArg (Multiset.count b) h
    have hz : (pair c c).count b=0 := by simp [pair,hbc]
    have htwo : (pair b b).count b=2 := by simp [pair]
    simp only [Multiset.count_add,hz,htwo, Nat.add_zero] at hh
    have hcount : 2 ≤ (pair i k).count b := by omega
    have hik : i=b ∧ k=b := by
      by_cases hi : b=i <;> by_cases hk : b=k <;> simp_all [pair,Multiset.count_cons]
    obtain ⟨hib,hkb⟩ := hik
    subst i
    subst k
    rw [add_comm (pair b b) (pair c c)] at h
    have ht := pair_eq (add_right_cancel h).symm
    exact Or.inl ⟨rfl,rfl,by tauto⟩

private theorem separate {A d L : ℤ} (bound : |d| < L) (eq : L*A+d=0) :
    A=0 ∧ d=0 := by
  obtain ⟨low,high⟩ := abs_lt.mp bound
  have pos : 0≤L := by omega
  have zero : A=0 := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with ha | ha
    · have h := mul_le_mul_of_nonneg_left (show A ≤ -1 by omega) pos
      linarith
    · have h := mul_le_mul_of_nonneg_left (show 1 ≤ A by omega) pos
      linarith
  exact ⟨zero, by simpa [zero] using eq⟩

def minusLetter {m : ℕ} (u v : Fin m → ℤ) (L : ℤ) (i j : Fin m) : ℤ :=
  L*(u i-u j)+v i

def plusLetter {m : ℕ} (u v : Fin m → ℤ) (L : ℤ) (i j : Fin m) : ℤ :=
  L*(u i+u j)+v i

theorem difference_midpoint_iff {m : ℕ} (u v : Fin m → ℤ) (unique : FourUnique u)
    (L : ℤ) (gap : ∀ i k b, |v i+v k-2*v b|<L) (i j b c k l : Fin m) :
    minusLetter u v L i j + minusLetter u v L k l = 2*minusLetter u v L b c ↔
      v i+v k=2*v b ∧ ((i=b ∧ k=b ∧ j=c ∧ l=c) ∨
      (b=c ∧ ((i=j ∧ k=l) ∨ (i=l ∧ k=j)))) := by
  constructor
  · intro ap
    have eq : L*(u i-u j+u k-u l-2*(u b-u c))+(v i+v k-2*v b)=0 := by
      unfold minusLetter at ap
      linear_combination ap
    obtain ⟨high,low⟩ := separate (gap i k b) eq
    have hi : u i+u k+u c+u c=u j+u l+u b+u b := by omega
    have h := unique _ _ _ _ _ _ _ _ hi
    change i ::ₘ k ::ₘ c ::ₘ c ::ₘ 0 = j ::ₘ l ::ₘ b ::ₘ b ::ₘ 0 at h
    exact ⟨by omega, four_labels (by simpa only [pair,Multiset.cons_add,zero_add] using h)⟩
  · rintro ⟨low,h | ⟨rfl,h⟩⟩
    · obtain ⟨rfl,rfl,rfl,rfl⟩ := h
      simp [minusLetter,two_mul]
    · rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> unfold minusLetter <;> linear_combination low

#print axioms difference_midpoint_iff

/-- An injective labeling makes all progressions in the sum alphabet constant. -/
theorem plus_midpoint_trivial {m : ℕ} (u v : Fin m → ℤ) (unique : FourUnique u)
    (inj : Function.Injective v) (L : ℤ) (gap : ∀ i k b, |v i+v k-2*v b|<L)
    (i j b c k l : Fin m)
    (ap : plusLetter u v L i j + plusLetter u v L k l = 2*plusLetter u v L b c) :
    i=b ∧ k=b ∧ j=c ∧ l=c := by
  have eq : L*(u i+u j+u k+u l-2*(u b+u c))+(v i+v k-2*v b)=0 := by
    unfold plusLetter at ap
    linear_combination ap
  obtain ⟨high,low⟩ := separate (gap i k b) eq
  have hi : u i+u k+u j+u l=u b+u b+u c+u c := by omega
  have h := unique _ _ _ _ _ _ _ _ hi
  change i ::ₘ k ::ₘ j ::ₘ l ::ₘ 0 = b ::ₘ b ::ₘ c ::ₘ c ::ₘ 0 at h
  have restrict (x : Fin m) (hx : x ∈ i ::ₘ k ::ₘ j ::ₘ l ::ₘ (0 : Multiset _)) :
      x=b ∨ x=c := by rw [h] at hx; simpa using hx
  have left := restrict i (by simp)
  have right := restrict k (by simp)
  have hik : i=b ∧ k=b := by
    rcases left with e|e <;> rcases right with f|f <;>
      rw [e,f] at low ⊢ <;> constructor <;> apply inj <;> omega
  obtain ⟨hi,hk⟩ := hik
  subst i
  subst k
  have hpair : pair j l = pair c c :=
    (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h)
  have hw := pair_eq hpair
  exact ⟨rfl,rfl,by tauto⟩

#print axioms plus_midpoint_trivial

end Erdos142LabeledHomometry
