import Triple
import Volume
open OMA.S_mo_428945 Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Six
open Classical
variable {S D : Finset Space} {a b c x y w : Space}


def apart (a b : Space) := a ≠ b ∧ a ≠ -b

lemma pick (h : Cluster S D) (f : Space → ℝ) (neg : ∀ v, f (-v) = -f v)
    (T : Finset Space) (small : T.card ≤ 5) :
    ∃ v ∈ D, 0 ≤ f v ∧ ∀ u ∈ T, apart u v := by
  obtain ⟨_,_,hd,_⟩ := expose h 0
  have sm : (spread T).card < D.card := by
    refine lt_of_le_of_lt (card_union_le _ _) ?_
    rw [card_image_of_injective _ neg_injective]
    omega
  obtain ⟨v,hv,n⟩ := exists_mem_notMem_of_card_lt_card sm
  rw [mem_spread,not_or] at n
  rcases le_total 0 (f v) with e|e
  · exact ⟨v,hv,e,fun u hu => ⟨fun eq => n.1 (eq ▸ hu),fun eq => n.2 (eq ▸ hu)⟩⟩
  · refine ⟨-v,h.sym _ hv,by rw [neg]; linarith,fun u hu => ?_⟩
    rw [apart,neg_neg]
    exact ⟨fun eq => n.2 (eq ▸ hu),fun eq => n.1 (eq ▸ hu)⟩

lemma scalar {x y z : ℝ} (px : 0 ≤ x) (py : 0 ≤ y) (hx : x < 1) (hy : y < 1)
    (lz : -1 < z) (hz : z < 1) (per : x+y-z ≤ 2) :
    x^2+y^2+z^2-x*y*z < 2 := by
  rcases le_total 0 z with p|p
  · have yz : 0 < 1-y*z := by nlinarith
    linarith only [mul_pos (sub_pos.mpr hx) yz,mul_nonneg px (sub_nonneg.mpr hx.le),
      mul_nonneg py (sub_nonneg.mpr hy.le),mul_nonneg p (sub_nonneg.mpr hz.le),
      mul_pos (sub_pos.mpr hy) (sub_pos.mpr hz)]
  · have e : 0 ≤ x+y-z := by linarith
    linarith only [mul_nonneg e (sub_nonneg.mpr per),
      mul_pos (mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)) (by linarith : 0 < 1+z),
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg px py) p]

def Loose (D : Finset Space) : Prop := ∀ a ∈ D, ∀ b ∈ D, a ≠ b → ⟪a,b⟫ < 1/2

def big (r : ℝ) := 1/2 < r^2 ∧ r^2 ≤ 1

lemma volume_bound (h : Cluster S D) (lo : Loose D) (ha : a ∈ D)
    (hb : b ∈ D) (hc : c ∈ D) (pb : 0 ≤ ⟪a,b⟫) (pc : 0 ≤ ⟪a,c⟫)
    (ab : apart a b) (ac : apart a c) (bc : apart b c) :
    big (vol a b c) := by
  have x := lo _ ha _ hb ab.1
  have y := lo _ ha _ hc ac.1
  have z := lo _ hb _ hc bc.1
  have l := lo _ hb _ (h.sym _ hc) bc.2
  rw [inner_neg_right] at l
  have per : 2*⟪a,b⟫+2*⟪a,c⟫-2*⟪b,c⟫ ≤ 2 := by
    have e := length3 h (h.sym _ ha) hb hc
    rw [inner_neg_left,inner_neg_left] at e
    rcases triple S D h _ (h.sym _ ha) _ hb _ hc with t|t
    · have r : -a+b = -c := eq_neg_of_add_eq_zero_left t
      have q := norm_add_sq_real (-a) b
      rw [r,norm_neg,norm_neg,inner_neg_left,h.unit _ ha,h.unit _ hb,h.unit _ hc] at q
      linarith
    · nlinarith
  have lowerBound := scalar (x:=2*⟪a,b⟫) (y:=2*⟪a,c⟫) (z:=2*⟪b,c⟫)
    (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) per
  have k := det3 a b c
  rw [dot_one h ha,dot_one h hb,dot_one h hc] at k
  have u := hadamard a b c (dot_one h ha) (dot_one h hb)
  rw [dot_one h hc] at u
  exact ⟨by linarith only [lowerBound,k],by nlinarith [sq_nonneg ⟪a,b⟫]⟩

lemma times {x y : ℝ} (hx : big x) (hy : big y) : 1/2 < |x*y| ∧ |x*y| ≤ 1 := by
  have l : 1/2* (1/2:ℝ) < (x*y)^2 := by
    rw [mul_pow]
    nlinarith [mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hy.1),hx.1,hy.1]
  have u : (x*y)^2 ≤ 1 := by
    rw [mul_pow]
    exact mul_le_one₀ hx.2 (sq_nonneg _) hy.2
  constructor <;> nlinarith [sq_abs (x*y),abs_nonneg (x*y)]

lemma incompatible {x y z : ℝ} (hx : 1/2 < |x| ∧ |x| ≤ 1) (hy : 1/2 < |y| ∧ |y| ≤ 1)
    (hz : 1/2 < |z| ∧ |z| ≤ 1) (eq : x-y+z=0) : False := by
  simp only [lt_abs,abs_le] at hx hy hz
  rcases hx.1 with h1|h1 <;> rcases hy.1 with h2|h2 <;> rcases hz.1 with h3|h3 <;> linarith
end Six
