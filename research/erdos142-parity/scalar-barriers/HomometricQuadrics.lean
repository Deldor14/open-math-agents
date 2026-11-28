import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Tactic

/-! Three-progressions on the two quadratic graphs with the same
additive difference data. Directions refer to the original (i,j) plane. -/

namespace Erdos142HomometricQuadrics

abbrev Point (R : Type*) := R × R × R

def positive {R : Type*} [CommRing R] (i j : R) : Point R := (i,j,i^2+j^2)
def negative {R : Type*} [CommRing R] (i j : R) : Point R := (i,-j,i^2-j^2)

/-- The midpoint defect of the height over the two symmetric endpoints. -/
theorem height_defect {R : Type*} [CommRing R] (x y h g s : R) :
    ((x-h)^2+s*(y-g)^2) + ((x+h)^2+s*(y+g)^2) - 2*(x^2+s*y^2) =
      2*(h^2+s*g^2) := by ring

private theorem positive_free_of_anisotropic {R : Type*} [CommRing R]
    (anisotropic : ∀ h g : R, 2*(h^2+g^2)=0 → h=0 ∧ g=0) :
    ThreeAPFree (Set.range (fun v : R×R => positive v.1 v.2)) := by
  rintro _ ⟨⟨a,b⟩,rfl⟩ _ ⟨⟨x,y⟩,rfl⟩ _ ⟨⟨c,d⟩,rfl⟩ ap
  have hx : a+c=x+x := congrArg Prod.fst ap
  have hy : b+d=y+y := congrArg (fun p : Point R => p.2.1) ap
  have hz : a^2+b^2+(c^2+d^2)=x^2+y^2+(x^2+y^2) := congrArg (fun p : Point R => p.2.2) ap
  have hc : c=2*x-a := by linear_combination hx
  have hd : d=2*y-b := by linear_combination hy
  rw [hc,hd] at hz
  obtain ⟨p,q⟩ := anisotropic (a-x) (b-y) (by linear_combination hz)
  rw [sub_eq_zero.mp p,sub_eq_zero.mp q]

/-- The integer paraboloid contains only constant three-progressions. -/
theorem positive_free_int : ThreeAPFree (Set.range (fun v : ℤ×ℤ => positive v.1 v.2)) := by
  apply positive_free_of_anisotropic
  intro h g eq
  constructor <;> nlinarith [sq_nonneg h,sq_nonneg g]

/-- Classification of *all* ordered triples in the negative quadric
over any integral domain of characteristic different from two. -/
theorem negative_ap_iff {R : Type*} [CommRing R] [IsDomain R] (odd : (2:R)≠0)
    (a b x y c d : R) :
    negative a b + negative c d = negative x y + negative x y ↔
      a+c=x+x ∧ b+d=y+y ∧ (a-x=b-y ∨ a-x= -(b-y)) := by
  constructor
  · intro ap
    have hx : a+c=x+x := congrArg Prod.fst ap
    have hy' : -b + -d = -y + -y := congrArg (fun p : Point R => p.2.1) ap
    have hy : b+d=y+y := by linear_combination -hy'
    have hz : a^2-b^2+(c^2-d^2)=x^2-y^2+(x^2-y^2) := congrArg (fun p : Point R => p.2.2) ap
    have hc : c=2*x-a := by linear_combination hx
    have hd : d=2*y-b := by linear_combination hy
    rw [hc,hd] at hz
    have curvature : 2*((a-x)-(b-y))*((a-x)+(b-y))=0 := by linear_combination hz
    rw [mul_assoc] at curvature
    rcases mul_eq_zero.mp ((mul_eq_zero.mp curvature).resolve_left odd) with h|h
    · exact ⟨hx,hy,Or.inl (sub_eq_zero.mp h)⟩
    · exact ⟨hx,hy,Or.inr (by linear_combination h)⟩
  · rintro ⟨hx,hy,sign⟩
    have hc : c=2*x-a := by linear_combination hx
    have hd : d=2*y-b := by linear_combination hy
    refine Prod.ext hx (Prod.ext ?_ ?_)
    · change -b + -d = -y + -y
      linear_combination -hy
    · change a^2-b^2+(c^2-d^2)=x^2-y^2+(x^2-y^2)
      rw [hc,hd]
      rcases sign with h|h
      · linear_combination 2*((a-x)+(b-y))*h
      · linear_combination 2*((a-x)-(b-y))*h

/-- On either diagonal the height is an affine function of its parameter,
and the reflected second coordinate is affine as well. -/
theorem negative_line {R : Type*} [CommRing R] (x y t s : R) (hs : s^2=1) :
    negative (x+t) (y+s*t) =
      (x+t, -y-s*t, (x^2-y^2)+2*(x-s*y)*t) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · change -(y+s*t) = -y-s*t
    ring
  · change (x+t)^2-(y+s*t)^2=(x^2-y^2)+2*(x-s*y)*t
    linear_combination -(t^2)*hs

private theorem two_nonzero {p : ℕ} (hp : p%4=3) : (2 : ZMod p)≠0 := by
  intro zero
  have dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using zero)
  have small := Nat.le_of_dvd (show 0<2 by decide) dvd
  omega

/-- The positive quadric also has no nonconstant three-progressions over
the prime fields in which minus one is a quadratic nonresidue. -/
theorem positive_free_prime (p : ℕ) [Fact p.Prime] (hp : p%4=3) :
    ThreeAPFree (Set.range (fun v : ZMod p × ZMod p => positive v.1 v.2)) := by
  apply positive_free_of_anisotropic
  intro h g eq
  have squares := (mul_eq_zero.mp eq).resolve_left (two_nonzero hp)
  have opposite : h^2 = -g^2 := by linear_combination squares
  constructor
  · by_contra h'
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq h' opposite hp
  · by_contra g'
    exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq' g' opposite hp

theorem negative_ap_prime (p : ℕ) [Fact p.Prime] (hp : p%4=3) (a b x y c d : ZMod p) :
    negative a b + negative c d = negative x y + negative x y ↔
      a+c=x+x ∧ b+d=y+y ∧ (a-x=b-y ∨ a-x= -(b-y)) :=
  negative_ap_iff (two_nonzero hp) _ _ _ _ _ _

#print axioms height_defect
#print axioms positive_free_int
#print axioms negative_ap_iff
#print axioms negative_line
#print axioms positive_free_prime
#print axioms negative_ap_prime
end Erdos142HomometricQuadrics
