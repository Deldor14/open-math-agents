import Transfer
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring

/-! A coordinate bound for integer currents, with arbitrary common factor.
Credit: @Deldor14 for MO 332294. -/
namespace Tiling
open Matrix Finset
variable {I E : Type} [Fintype I] [DecidableEq I] [Fintype E] [DecidableEq E]

omit [DecidableEq E] in
lemma gram_ne (D : Matrix E I ℤ)
    (ker : ∀ x : I → ℤ, D *ᵥ x = 0 → x = 0) : (Dᵀ * D).det ≠ 0 := by
  intro eq
  obtain ⟨x,hx,h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr eq
  rw [← mulVec_mulVec] at h
  have t := congrArg (fun y => x ⬝ᵥ y) h
  change x ⬝ᵥ (Dᵀ *ᵥ (D *ᵥ x)) = x ⬝ᵥ (0 : I → ℤ) at t
  rw [dotProduct_mulVec,vecMul_transpose,dotProduct_zero] at t
  exact hx (ker x (dotProduct_self_eq_zero.mp t))

/-- Subtracting the old equation, with suitable coefficients, creates a kernel
vector. Thus the determinant ratio measures an individual coordinate. -/
lemma ratio (D : Matrix E I ℤ) (o : I) (z : I → ℤ) (hz : z ≠ 0) (w : ℤ)
    (balance : ∀ j, ((Dᵀ * D) *ᵥ z) j = if j = o then w else 0) (e : E) :
    w * (selectRow D o e * D).det = (D *ᵥ z) e * (Dᵀ * D).det := by
  let G := Dᵀ * D
  let d := (D *ᵥ z) e
  have eq : selectRow D o e * D = G.updateRow o (D e) := by
    ext i j
    by_cases h : i = o <;> simp [h,G,selectRow,updateRow_apply,mul_apply]
  have dot : G o ⬝ᵥ z = w := by
    change ((Dᵀ * D) *ᵥ z) o = w
    rw [balance, if_pos rfl]
  have dot' : D e ⬝ᵥ z = d := rfl
  have van : (G.updateRow o (w • D e + (-d) • G o)).det = 0 := by
    apply Matrix.exists_mulVec_eq_zero_iff.mp
    refine ⟨z,hz,?_⟩
    rw [updateRow_mulVec,add_dotProduct,smul_dotProduct,smul_dotProduct,dot,dot',smul_eq_mul,smul_eq_mul]
    ext i
    by_cases h : i = o
    · simp [h]; ring
    · simpa [h,G] using balance i
  rw [det_updateRow_add,det_updateRow_smul,det_updateRow_smul,updateRow_eq_self] at van
  rw [eq]
  change w * (G.updateRow o (D e)).det = d * G.det
  exact sub_eq_zero.mp (by simpa [sub_eq_add_neg] using van)

theorem current_bound (S : Finset ℕ) (D : Matrix S I ℤ) (tu : D.IsTotallyUnimodular)
    (ker : ∀ x : I → ℤ, D *ᵥ x = 0 → x = 0) (o : I) (z : I → ℤ) (hz : z ≠ 0)
    (drop : ∀ e : S, (D *ᵥ z) e = (e.val : ℤ))
    (W : ℕ)
    (balance : ∀ j, ((Dᵀ * D) *ᵥ z) j = if j = o then (W : ℤ) else 0)
    (i : ℕ) (hi : i ∈ S) :
    i ≤ S.gcd id * (S.card-1).choose ((S.card-1)/2) := by
  let L := (Dᵀ * D).det.natAbs
  have hL : 0 < L := Int.natAbs_pos.mpr (gram_ne D ker)
  let t (j : S) := (selectRow D o j * D).det.natAbs
  have ht (j : S) : W * t j = L * j.val := by
    have h := congrArg Int.natAbs (ratio D o z hz W balance j)
    rw [drop,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_natCast,mul_comm j.val] at h
    exact h
  have hd : W ∣ S.gcd (fun x => L * id x) :=
    Finset.dvd_gcd fun j hj => ⟨t ⟨j,hj⟩,(ht ⟨j,hj⟩).symm⟩
  rw [Finset.gcd_mul_left,normalize_eq] at hd
  have hpos : 0 < L * S.gcd id := by
    apply Nat.mul_pos hL
    apply Nat.pos_of_ne_zero
    intro he
    have xx : ∀ j : S, j.val = 0 := fun j => by
      have g : S.gcd id ∣ id j.val := gcd_dvd j.property
      rwa [he,zero_dvd_iff] at g
    apply hz
    exact ker z (by ext j; rw [drop,xx]; simp)
  have bound : t ⟨i,hi⟩ ≤ (S.card-1).choose ((S.card-1)/2) := by
    have a := transfer_bound D tu o ⟨i,hi⟩
    rw [Fintype.card_coe,← Int.natCast_natAbs] at a
    exact (Int.ofNat_le.mp a).trans (Nat.choose_le_middle _ _)
  apply Nat.le_of_mul_le_mul_left _ hL
  rw [← mul_assoc]
  calc
    L * i = W * t ⟨i,hi⟩ := (ht ⟨i,hi⟩).symm
    _ ≤ _ := Nat.mul_le_mul (Nat.le_of_dvd hpos hd) bound
end Tiling
