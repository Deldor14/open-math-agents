import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

/-! An integer alphabet in one period and its translate by a full period
together realize every potentially nonconstant cyclic three-progression. -/

namespace Erdos142TwinCyclicLift

def twin (B : Set ℤ) (t : ℤ) : Set ℤ := B ∪ (fun b => b+t) '' B

private theorem original {B : Set ℤ} {x t : ℤ} (hx : x∈B) : x∈twin B t := Or.inl hx

private theorem shifted {B : Set ℤ} {x t : ℤ} (hx : x∈B) : x+t∈twin B t :=
  Or.inr ⟨x,hx,rfl⟩

private theorem representative {B : Set ℤ} {p t : ℤ} (hp : p∈twin B t) :
    ∃ x∈B, p=x ∨ p=x+t := by
  rcases hp with hx | ⟨x,hx,rfl⟩
  · exact ⟨p,hx,Or.inl rfl⟩
  · exact ⟨x,hx,Or.inr rfl⟩

private theorem congruent {p x t : ℤ} (h : p=x ∨ p=x+t) : x ≡ p [ZMOD t] := by
  rcases h with rfl | rfl
  · rfl
  · exact Int.modEq_iff_dvd.mpr (by simp)

/-- The period may be even. In particular the cyclic condition also
tests two identical endpoints and a possible antipodal midpoint. -/
theorem twin_free_iff (t : ℤ) (ht : 0<t) (B : Set ℤ) (bounds : B ⊆ Set.Ico 0 t) :
    ThreeAPFree (twin B t) ↔
      ∀ x∈B, ∀ y∈B, ∀ z∈B, x+z ≡ 2*y [ZMOD t] → x=y ∧ y=z := by
  constructor
  · intro free x hx y hy z hz congr
    obtain ⟨xlo,xhi⟩ := bounds hx
    obtain ⟨ylo,yhi⟩ := bounds hy
    obtain ⟨zlo,zhi⟩ := bounds hz
    obtain ⟨k,eq⟩ := Int.modEq_iff_add_fac.mp congr
    have upper : k<2 := by
      by_contra! h
      have m := mul_le_mul_of_nonneg_left h ht.le
      linarith
    have lower : -2<k := by
      by_contra! h
      have m := mul_le_mul_of_nonneg_left h ht.le
      linarith
    interval_cases k
    · have impossible := free (original hx) (shifted hy) (shifted hz) (by linarith)
      omega
    · have same := free (original hx) (original hy) (original hz) (by linarith)
      exact ⟨same,by linarith⟩
    · have same := free (original hx) (original hy) (shifted hz) (by linarith)
      omega
  · intro cyclic A hA C hC D hD eq
    obtain ⟨x,hx,rx⟩ := representative hA
    obtain ⟨y,hy,ry⟩ := representative hC
    obtain ⟨z,hz,rz⟩ := representative hD
    have outer := (congruent rx).add (congruent rz)
    rw [eq] at outer
    have triple := outer.trans ((congruent ry).add (congruent ry)).symm
    rw [←two_mul] at triple
    obtain ⟨rfl,rfl⟩ := cyclic x hx y hy z hz triple
    rcases rx with rfl|rfl <;> rcases ry with rfl|rfl <;> rcases rz with rfl|rfl <;> omega

/-- In even period the two opposite residues already force an integer
progression with endpoints in the two copies of the first residue. -/
theorem antipodal_pair {B : Set ℤ} {x d : ℤ} (hd : 0<d) (hx : x∈B) (hy : x+d∈B) :
    ¬ ThreeAPFree (twin B (2*d)) := by
  intro free
  have h := free (original hx) (original hy) (shifted hx) (by omega)
  omega

#print axioms twin_free_iff
#print axioms antipodal_pair
end Erdos142TwinCyclicLift
