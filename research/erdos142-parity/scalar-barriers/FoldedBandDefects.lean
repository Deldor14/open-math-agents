import Mathlib.Combinatorics.Additive.AP.Three.Defs
import Mathlib.Tactic
open scoped Pointwise

namespace FoldedBandDefects

/-- The five offset bands, before encoding the two labels in an integer. -/
inductive Band | low₂ | low₁ | center | high₁ | high₂
open Band

def coef : Band → ℤ
  | low₂ => -2 | low₁ => -1 | center => 0 | high₁ => 1 | high₂ => 2

def off (e b : ℤ) : Band → ℤ
  | low₂ => -(2*e+b) | low₁ => -e | center => e | high₁ => e | high₂ => 2*e+b

def point (e b : ℤ) (a : Band) (u : ℤ) : ℤ × ℤ × ℤ :=
  (coef a, coef a*u, off e b a)

/-- The full list of local defects when the two high labels are in progression. -/
theorem defect (S : Set ℤ) (hs : ThreeAPFree S)
    (i j l : ℤ) (hi : i∈S) (hj : j∈S) (hl : l∈S)
    (a m c : Band) (e b : ℤ)
    (coarse : coef a + coef c = coef m + coef m)
    (fine : coef a*i + coef c*l = coef m*j + coef m*j) :
    (point e b a i = point e b m j ∧ point e b c l = point e b m j) ∨
      off e b a + off e b c - 2*off e b m ∈ ({-2*e, e+b, e-b} : Set ℤ) := by
  cases a <;> cases m <;> cases c <;>
    simp [coef] at coarse <;> simp [coef] at fine <;>
    simp [point, coef, off] <;> first
      | omega
      | have heq : i+l=j+j := by omega
        have hij := hs hi hj hl heq
        omega


private theorem no_carry {D n : ℤ} (hD : 0<D) (lo : -D<D*n) (hi : D*n<D) : n=0 := by
  by_contra hn
  rcases lt_or_gt_of_ne hn with h|h
  · have : n≤ -1 := by omega
    have := mul_le_mul_of_nonneg_left this hD.le
    linarith
  · have : 1≤n := by omega
    have := mul_le_mul_of_nonneg_left this hD.le
    linarith

def label (t : ℤ) (a : Band) (i : ℤ) := coef a*(10*t+i)
def site (D t e b : ℤ) (a : Band) (i : ℤ) := D*label t a i + off e b a

private theorem band_range (a : Band) {t i : ℤ} (lo : 0 ≤ i) (hi : i < t) :
    -2*t ≤ coef a*i ∧ coef a*i ≤ 2*t := by
  cases a <;> simp [coef] <;> omega

/-- Project an actual small integer defect into the finite band calculation. -/
theorem site_defect {t D e b K M : ℤ} (S : Set ℤ) (hS : ThreeAPFree S)
    (inside : ∀ i∈S, 0 ≤ i ∧ i < t)
    (bounded : ∀ a, -M ≤ off e b a ∧ off e b a ≤ M)
    (scale : K + 4*M < D) (hK : 0≤K)
    {i j l : ℤ} (hi : i∈S) (hj : j∈S) (hl : l∈S) (a m c : Band)
    (small : -K ≤ site D t e b a i + site D t e b c l - 2*site D t e b m j ∧
      site D t e b a i + site D t e b c l - 2*site D t e b m j ≤ K) :
    (site D t e b a i = site D t e b m j ∧ site D t e b c l = site D t e b m j) ∨
      site D t e b a i + site D t e b c l - 2*site D t e b m j ∈
        ({-2*e, e+b, e-b} : Set ℤ) := by
  obtain ⟨ha,ha'⟩ := bounded a
  obtain ⟨hm,hm'⟩ := bounded m
  obtain ⟨hc,hc'⟩ := bounded c
  obtain ⟨ilo,ihi⟩ := inside i hi
  obtain ⟨jlo,jhi⟩ := inside j hj
  obtain ⟨llo,lhi⟩ := inside l hl
  obtain ⟨ai,ai'⟩ := band_range a ilo ihi
  obtain ⟨mj,mj'⟩ := band_range m jlo jhi
  obtain ⟨cl,cl'⟩ := band_range c llo lhi
  rcases small with ⟨hmin,hmax⟩
  simp only [site] at hmin hmax
  have hlabel : label t a i + label t c l - 2*label t m j = 0 := by
    apply no_carry (D := D) (by omega) <;> linarith
  have offeq : site D t e b a i + site D t e b c l - 2*site D t e b m j =
      off e b a + off e b c - 2*off e b m := by
    simp only [site]
    linear_combination D * hlabel
  simp only [label] at hlabel
  have hcoef : coef a + coef c - 2*coef m = 0 := by
    apply no_carry (D := 10*t) (by omega) <;> linarith
  have hfine : coef a*i + coef c*l = coef m*j + coef m*j := by
    linear_combination hlabel - 10*t*hcoef
  rcases defect S hS i j l hi hj hl a m c e b (by omega) hfine with ⟨h₁,h₂⟩|h
  · left
    simp only [point, Prod.mk.injEq] at h₁ h₂
    simp only [site,label,mul_add]
    rw [h₁.2.1,h₂.2.1,h₁.1,h₂.1,h₁.2.2,h₂.2.2]
    exact ⟨rfl,rfl⟩
  · exact Or.inr (offeq ▸ h)


def bandSet (D t e b : ℤ) (S : Set ℤ) : Set ℤ :=
  {x | ∃ i ∈ S, ∃ a, x = site D t e b a i}

/-- The unpadded sum host is free at every scale, for either diameter parity. -/
theorem sum_free {t L W e : ℤ} (S : Set ℤ) (hS : ThreeAPFree S)
    (inside : ∀ i∈S, 0 ≤ i ∧ i < t) (parity : e=1 ∨ e=2)
    (hW : 0≤W) (spaced : 4*W+44 < L)
    (extent : ∀ x∈bandSet 100 t e (10-e) S, -W ≤ x ∧ x ≤ W) :
    ThreeAPFree (bandSet 100 t e (10-e) S + bandSet L t 1 9 S) := by
  rintro _ ⟨x,hx,X,hX,rfl⟩ _ ⟨y,hy,Y,hY,rfl⟩ _ ⟨z,hz,Z,hZ,rfl⟩ h
  dsimp only at h ⊢
  have bx := extent x hx
  have by' := extent y hy
  have bz := extent z hz
  obtain ⟨i,hi,a,rfl⟩ := hx
  obtain ⟨j,hj,m,rfl⟩ := hy
  obtain ⟨l,hl,c,rfl⟩ := hz
  obtain ⟨u,hu,A,rfl⟩ := hX
  obtain ⟨v,hv,M,rfl⟩ := hY
  obtain ⟨w,hw,C,rfl⟩ := hZ
  have bf := site_defect (e := 1) (b := 9) (M := 11) (K := 4*W) S hS inside
    (fun a => by cases a <;> decide) spaced (by omega) hu hv hw A M C (by constructor <;> linarith [bx.1,bx.2,by'.1,by'.2,bz.1,bz.2])
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at bf
  have sm : -10 ≤ site 100 t e (10-e) a i + site 100 t e (10-e) c l -
      2*site 100 t e (10-e) m j ∧ site 100 t e (10-e) a i + site 100 t e (10-e) c l -
      2*site 100 t e (10-e) m j ≤ 10 := by rcases bf with h'|h'|h'|h' <;> omega
  have be := site_defect (e := e) (b := 10-e) (M := 12) S hS inside
    (fun a => by cases a <;> rcases parity with rfl|rfl <;> decide)
    (by decide) (by decide) hi hj hl a m c sm
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at be
  rcases bf with h'|h'|h'|h' <;> rcases be with h''|h''|h''|h'' <;> omega

#print axioms sum_free
#print axioms site_defect
#print axioms defect
end FoldedBandDefects
