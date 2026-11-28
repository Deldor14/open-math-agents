import Mathlib

/-! Orientations of finite additive digit codes. A doubled letter has value
`2*x`; an added letter has value `a+x`, where the anchor belongs to the
same alphabet. Shattering forces uniqueness for the enlarged letter values. -/

namespace Erdos142OrientedDigits

def sign (s : Bool) : ℤ := if s then 1 else -1

def letter (a x : ℤ) (added : Bool) : ℤ := if added then a+x else 2*x

/-- A mixed pair prescribes the orientation given by its first label.
Pairs with equal labels admit either orientation. -/
theorem letter_defect {E : Set ℤ} (a x y : E) (k l s : Bool) (h : k=l ∨ s=k) :
    ∃ X Y Z : E, letter a x k - letter a y l =
      sign s * ((X:ℤ) + Z - 2*Y) := by
  cases k <;> cases l <;> cases s
  · exact ⟨y,x,y,by simp [letter, sign]; ring⟩
  · exact ⟨x,y,x,by simp [letter, sign]; ring⟩
  · exact ⟨a,x,y,by simp [letter, sign]⟩
  · simp at h
  · simp at h
  · exact ⟨a,y,x,by simp [letter, sign]⟩
  · exact ⟨y,x,x,by simp [letter, sign]; ring⟩
  · exact ⟨x,y,y,by simp [letter, sign]; ring⟩

variable {ι : Type*} [Fintype ι] {E : ι → Set ℤ}

abbrev Word (E : ι → Set ℤ) := (i : ι) → E i

def encode (s : ι → Bool) (x : Word E) : ℤ := ∑ i, sign (s i)*(x i : ℤ)

def swap (s : ι → Bool) (x y : Word E) : Word E := fun i => if s i then x i else y i

omit [Fintype ι] in
theorem swap_involutive (s : ι → Bool) :
    Function.Involutive (fun p : Word E × Word E => (swap s p.1 p.2, swap s p.2 p.1)) := by
  intro ⟨x,y⟩
  apply Prod.ext
  · funext i
    cases h : s i <;> simp [swap,h]
  · funext i
    cases h : s i <;> simp [swap,h]

/-- The involution swapping the two digits at every negative coordinate
preserves their difference when changing from signed to unsigned sums. -/
theorem swap_difference (s : ι → Bool) (x y : Word E) :
    encode (fun _ => true) (swap s x y) - encode (fun _ => true) (swap s y x) =
      encode s x - encode s y := by
  simp only [encode, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases h : s i <;> simp [h,swap,sign]
  ring

theorem oriented_proper (proper : Function.Injective (encode (E:=E) fun _ => true))
    (s : ι → Bool) : Function.Injective (encode (E:=E) s) := by
  intro x y he
  have hv := swap_difference s x y
  rw [he,sub_self,sub_eq_zero] at hv
  have hs := proper hv
  funext i
  have hi := congrFun hs i
  cases h : s i
  · simpa only [swap,h, Bool.false_eq_true, ↓reduceIte] using hi.symm
  · simpa only [swap,h, ↓reduceIte] using hi

/-- On a properly coded 3-free sum, all three words in a midpoint relation
are equal. -/
def Good (E : ι → Set ℤ) (s : ι → Bool) : Prop :=
  ∀ x y z : Word E, encode s x + encode s z = 2*encode s y → x=y ∧ z=y

theorem good_of_three_free {s : ι → Bool}
    (proper : Function.Injective (encode (E:=E) fun _ => true))
    (free : ∀ x y z : Word E, encode s x + encode s z = 2*encode s y →
      encode s x = encode s y) : Good E s := by
  intro x y z he
  have h := free x y z he
  exact ⟨oriented_proper proper s h, oriented_proper proper s (by omega)⟩

/-- If every sign pattern on `I` extends to a good orientation, two sums of
enlarged letters can agree only when each individual letter value agrees.
The same value may carry either label when the anchor is repeated. -/
theorem enlarged_unique {I : Set ι}
    (extend : ∀ k : ι → Bool, ∃ s : ι → Bool, (∀ i ∈ I, s i = k i) ∧ Good E s)
    (a x y : Word E) (k l : ι → Bool)
    (hk : ∀ i, k i = true → i ∈ I) (hl : ∀ i, l i = true → i ∈ I)
    (he : (∑ i, letter (a i) (x i) (k i)) = ∑ i, letter (a i) (y i) (l i)) :
    ∀ i, letter (a i) (x i) (k i) = letter (a i) (y i) (l i) := by
  classical
  obtain ⟨s, hext, good⟩ := extend k
  have admissible (i : ι) : k i = l i ∨ s i = k i := by
    by_cases h : i ∈ I
    · exact Or.inr (hext i h)
    · have hx := mt (hk i) h
      have hy := mt (hl i) h
      exact Or.inl (by cases h₁ : k i <;> cases h₂ : l i <;> simp_all)
  choose X Y Z h using fun i => letter_defect (a i) (x i) (y i) (k i) (l i) (s i) (admissible i)
  have hcoord (i : ι) : letter (a i) (x i) (k i) - letter (a i) (y i) (l i) =
      sign (s i)*(X i:ℤ) + sign (s i)*(Z i:ℤ) -
      sign (s i)*(Y i:ℤ) - sign (s i)*(Y i:ℤ) := by rw [h i]; ring
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun i _ => hcoord i)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib] at hs
  obtain ⟨hX,hZ⟩ := good X Y Z (by unfold encode; omega)
  subst X
  subst Z
  intro i
  have hi := hcoord i
  omega

#print axioms letter_defect
#print axioms swap_involutive
#print axioms oriented_proper
#print axioms enlarged_unique

end Erdos142OrientedDigits
