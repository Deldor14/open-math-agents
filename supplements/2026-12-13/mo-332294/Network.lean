import Balance
import Current
import Mathlib.Data.Finset.Max

/-! Collapse all horizontal boundaries at a given elevation to one node.
The top is grounded. Every remaining level has an outgoing tile, enough
for a zero-kernel proof without any planarity or connectivity hypothesis.
Credit: @Deldor14 for MO 332294, building on LTS note #1635640. -/
namespace Tiling
open Matrix Finset
variable {S : Finset ℕ} {y : ℕ → ℕ} {H W : ℕ}

def D (S : Finset ℕ) (y : ℕ → ℕ) : Matrix S (S.image y) ℤ :=
  incidence (fun i => y i.val) (fun i => y i.val+i.val) Subtype.val

def extend (x : S.image y → ℤ) (h : ℕ) : ℤ :=
  if hh : h ∈ S.image y then x ⟨h,hh⟩ else 0

private lemma evaluation (x : S.image y → ℤ) (h : ℕ) :
    ∑ j : S.image y, (if h = j.val then (1 : ℤ) else 0) * x j = extend x h := by
  by_cases hh : h ∈ S.image y
  · rw [Fintype.sum_eq_single (⟨h,hh⟩ : S.image y)]
    · simp [extend,hh]
    intro k ne
    have d : h ≠ k.val := fun e => ne (Subtype.ext e.symm)
    simp [d]
  · rw [extend,dif_neg hh]
    apply sum_eq_zero
    intro k _
    have d : h ≠ k.val := fun e => hh (e ▸ k.property)
    simp [d]

lemma potential (x : S.image y → ℤ) (i : S) :
    (D S y *ᵥ x) i = extend x (y i.val) - extend x (y i.val+i.val) := by
  simp only [mulVec,dotProduct,D,incidence,of_apply,sub_mul,sum_sub_distrib,evaluation]

lemma trivial_kernel (positive : ∀ i ∈ S, 0 < i)
    (x : S.image y → ℤ) (hx : D S y *ᵥ x = 0) : x = 0 := by
  by_contra hn
  obtain ⟨k,hk⟩ := Function.ne_iff.mp hn
  let R := univ.filter (fun j : S.image y => x j ≠ 0)
  obtain ⟨v,hv,mx⟩ := R.exists_max_image (fun j => j.val) ⟨k,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
  have ne := (mem_filter.mp hv).2
  obtain ⟨i,hi,hy⟩ := mem_image.mp v.property
  have e := potential x ⟨i,hi⟩
  rw [hx,Pi.zero_apply] at e
  have ex : extend x (y i) = x v := by simp [hy,extend,v.property]
  change 0 = extend x (y i) - extend x (y i+i) at e
  rw [ex] at e
  have eq := sub_eq_zero.mp e.symm
  unfold extend at eq
  split at eq
  next h =>
    have le := mx ⟨y i+i,h⟩ (mem_filter.mpr ⟨mem_univ _,eq ▸ ne⟩)
    change y i+i ≤ v.val at le
    have := positive i hi
    omega
  next => exact ne eq

lemma height_drop (positive : ∀ i ∈ S, 0 < i)
    (fit : ∀ i ∈ S, y i+i ≤ H) (full : ∀ h < H, width S y h = W)
    (e : S) :
    (D S y *ᵥ (fun j => (H : ℤ) - j.val)) e = e.val := by
  have base : y e.val ∈ S.image y := mem_image_of_mem y e.property
  rw [potential]
  by_cases h : y e.val+e.val ∈ S.image y
  · simp [extend,base,h]
  · have eq := fit e.val e.property
    have nt := mt (next_level full _ e.property (positive _ e.property)) h
    simp [extend,base,h]
    omega

lemma flux (j : S.image y) :
    ((D S y)ᵀ *ᵥ (fun i : S => (i.val : ℤ))) j =
      (amount S y j.val : ℤ) - amount S (fun i => y i+i) j.val := by
  simp only [mulVec,dotProduct,D,incidence,transpose_apply,of_apply,sub_mul,sum_sub_distrib]
  unfold amount
  rw [sum_subtype S (p := fun i => i ∈ S) (F := (inferInstance : Fintype S)) (fun _ => Iff.rfl),
      sum_subtype S (p := fun i => i ∈ S) (F := (inferInstance : Fintype S)) (fun _ => Iff.rfl)]
  simp [ite_mul]

theorem perTile : TileBound := by
  intro S positive tiles i hi
  obtain ⟨W,H,y,hw,hh,fit,full⟩ := rows S tiles
  let o : S.image y := ⟨0,starts_zero full hw hh⟩
  let z := fun j : S.image y => (H : ℤ) - j.val
  have hz : z ≠ 0 := by
    intro he
    have hh' := congrFun he o
    simp [z,o] at hh'
    omega
  have drop : ∀ e : S, (D S y *ᵥ z) e = e.val := height_drop positive fit full
  have flow : ∀ j, (((D S y)ᵀ * D S y) *ᵥ z) j = if j = o then (W : ℤ) else 0 := by
    intro j
    rw [← mulVec_mulVec,funext drop,flux]
    obtain ⟨a,ha,e⟩ := mem_image.mp j.property
    have h : j.val < H := by have := positive a ha; have := fit a ha; omega
    rw [conserve full j.val h]
    have eq : j = o ↔ j.val = 0 := Subtype.ext_iff
    by_cases h0 : j.val = 0 <;> simp [eq,h0]
  have tu : (D S y).IsTotallyUnimodular := incTU _ _ _ Subtype.val_injective
  exact current_bound S (D S y) tu (trivial_kernel positive) o z hz drop W flow i hi
end Tiling
