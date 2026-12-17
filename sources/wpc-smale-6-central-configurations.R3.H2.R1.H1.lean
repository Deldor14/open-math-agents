import OMAReductions.R_wpc_smale_6_central_configurations_R3_H2_R1

/-!
Moulton finiteness for labelled collinear central configurations.
References: R. Moeckel, Lectures on Central Configurations, section 9, Proposition 18.
The target asks only for finiteness. We project a line onto real coordinates by
a real-linear functional, then absorb the force multiplier into the length unit.
The resulting real representatives inject into the finite set of order relations.

Credits: @pyaf (statement), @hristovassilev (R3), @zxcipo753 (parent).
The real comparison and scaling lemmas through positive_cube_root are adapted
from @pRizz, reductions/wpc-smale-6-central-configurations.R1.H2.R1.H2.R1.lean
in lefttosolve2/open-math-agents. The single parent import does not expose them.
-/

open Finset
open OMA.S_wpc_smale_6_central_configurations (IsCentralConfiguration centreOfMass)

namespace MoultonLine

private theorem force_pos_form {d : ℝ} (hd : 0 < d) : d / |d| ^ 3 = 1 / d ^ 2 := by
  rw [abs_of_pos hd]
  field_simp [hd.ne']

private theorem force_neg_form {d : ℝ} (hd : d < 0) : d / |d| ^ 3 = -(1 / d ^ 2) := by
  rw [abs_of_neg hd]
  field_simp [hd.ne]

private theorem force_antitone {s t : ℝ} (hst : s ≤ t)
    (hsign : (0 < s ∧ 0 < t) ∨ (s < 0 ∧ t < 0)) : t / |t| ^ 3 ≤ s / |s| ^ 3 := by
  rcases hsign with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [force_pos_form hs, force_pos_form ht]
    have hp := mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ t + s by positivity)
    exact one_div_le_one_div_of_le (pow_pos hs _) (by nlinarith only [hp])
  · rw [force_neg_form hs, force_neg_form ht]
    have hp := mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ -(s + t) by linarith)
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht.ne
    exact neg_le_neg (one_div_le_one_div_of_le ht2 (by nlinarith only [hp]))

private theorem multiplier_neg {ι : Type*} [Fintype ι] [Nontrivial ι] [DecidableEq ι]
    {m x : ι → ℝ} {c l : ℝ} (hm : ∀ i, 0 < m i) (hx : Function.Injective x)
    (heq : ∀ i, (∑ j ∈ univ.erase i, m j * ((x j - x i) / |x j - x i| ^ 3)) = l * (x i - c)) : l < 0 := by
  obtain ⟨lo, _, hlo⟩ := exists_min_image (univ : Finset ι) x univ_nonempty
  obtain ⟨hi, _, hhi⟩ := exists_max_image (univ : Finset ι) x univ_nonempty
  have hp (j : ι) (hj : j ∈ univ.erase lo) : 0 < m j * ((x j - x lo) / |x j - x lo| ^ 3) := by
    have hne := (mem_erase.mp hj).1
    have hlt : x lo < x j := lt_of_le_of_ne (hlo j (mem_univ j))
      (fun h => hne (hx h).symm)
    exact mul_pos (hm j) (div_pos (sub_pos.mpr hlt) (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hlt.ne')) 3))
  have hlpos : 0 < (∑ j ∈ univ.erase lo, m j * ((x j - x lo) / |x j - x lo| ^ 3)) := by
    apply sum_pos' (fun j hj => (hp j hj).le)
    obtain ⟨j, hj⟩ := exists_ne lo
    exact ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩, hp j (mem_erase.mpr ⟨hj, mem_univ j⟩)⟩
  have hhneg : (∑ j ∈ univ.erase hi, m j * ((x j - x hi) / |x j - x hi| ^ 3)) ≤ 0 := by
    apply sum_nonpos
    intro j _
    have hj := hhi j (mem_univ j)
    exact mul_nonpos_of_nonneg_of_nonpos (hm j).le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hj) (pow_nonneg (abs_nonneg _) _))
  by_contra! hl
  have hn := mul_le_mul_of_nonneg_left (sub_le_sub_right (hlo hi (mem_univ hi)) c) hl
  rw [heq] at hlpos hhneg
  linarith only [hlpos, hhneg, hn]

/-- When the multiplier and center agree, two ordered real configurations coincide. -/
private theorem comparison {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {m x y : ι → ℝ} {c l : ℝ} (hm : ∀ i, 0 ≤ m i)
    (hx : Function.Injective x)
    (horder : ∀ i j, x i < x j ↔ y i < y j) (hl : l < 0)
    (hfx : ∀ i, (∑ j ∈ univ.erase i, m j * ((x j - x i) / |x j - x i| ^ 3)) = l * (x i - c))
    (hfy : ∀ i, (∑ j ∈ univ.erase i, m j * ((y j - y i) / |y j - y i| ^ 3)) = l * (y i - c)) : ∀ j, x j ≤ y j := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => x j - y j) univ_nonempty
  have hf : (∑ j ∈ univ.erase i, m j * ((y j - y i) / |y j - y i| ^ 3)) ≤ (∑ j ∈ univ.erase i, m j * ((x j - x i) / |x j - x i| ^ 3)) := by
    apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (hm j)
    apply force_antitone (by have := hi j (mem_univ j); linarith)
    rcases lt_or_gt_of_ne (fun h => (mem_erase.mp hj).1 (hx h)) with h | h
    · exact Or.inr ⟨sub_neg.mpr h, sub_neg.mpr ((horder j i).mp h)⟩
    · exact Or.inl ⟨sub_pos.mpr h, sub_pos.mpr ((horder i j).mp h)⟩
  rw [hfy, hfx] at hf
  have hxy : x i ≤ y i := by
    by_contra! h
    have hc := mul_lt_mul_of_neg_left (sub_lt_sub_right h c) hl
    linarith only [hf, hc]
  intro j
  have hdiff := hi j (mem_univ j)
  linarith only [hxy, hdiff]

private theorem force_scale {s d : ℝ} (hs : 0 < s) :
    (s * d) / |s * d| ^ 3 = (d / |d| ^ 3) / s ^ 2 := by
  by_cases hd : d = 0
  · simp [hd]
  · rw [abs_mul, abs_of_pos hs, mul_pow]
    field_simp [hs.ne', abs_ne_zero.mpr hd]

private theorem lineForce_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m y : ι → ℝ) (i : ι) {s : ℝ} (b : ℝ) (hs : 0 < s) :
    (∑ j ∈ univ.erase i, m j * (((s * y j + b) - (s * y i + b)) / |(s * y j + b) - (s * y i + b)| ^ 3)) = (∑ j ∈ univ.erase i, m j * ((y j - y i) / |y j - y i| ^ 3)) / s ^ 2 := by
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro j _
  rw [show s * y j + b - (s * y i + b) = s * (y j - y i) by ring, force_scale hs]
  ring

private theorem positive_cube_root {r : ℝ} (hr : 0 < r) : ∃ s : ℝ, 0 < s ∧ s ^ 3 = r := by
  refine ⟨r ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos hr _, ?_⟩
  rw [← Real.rpow_mul_natCast hr.le]
  norm_num



variable {n : ℕ} {m : Fin n → ℝ}

private noncomputable def fieldAt (m x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j ∈ univ.erase i, m j * ((x j - x i) / |x j - x i| ^ 3)

/-- Project on the given line, keeping its length unit in the multiplier. -/
private theorem project {q : Fin n → ℂ} (hq : IsCentralConfiguration m q)
    {z v : ℂ} (hv : v ≠ 0) {x : Fin n → ℝ} (h : ∀ i, q i = z + (x i : ℂ) * v) :
    Function.Injective x ∧ ∃ c l : ℝ, ∀ i, fieldAt m x i = l * (x i - c) := by
  obtain ⟨hi, l, hl⟩ := hq
  let P : ℂ →ₗ[ℝ] ℝ := Complex.reLm.comp (LinearMap.mulRight ℝ v⁻¹)
  have hP (i : Fin n) : P (q i) = P z + x i := by
    rw [h, map_add]
    change P z + ((x i : ℂ) * v * v⁻¹).re = _
    rw [mul_assoc, mul_inv_cancel₀ hv, mul_one, Complex.ofReal_re]
  refine ⟨fun i j he => hi (by rw [h i, h j, he]), P (centreOfMass m q) - P z, l * ‖v‖ ^ 3, ?_⟩
  intro i
  have hh := congrArg P (hl i)
  simp only [map_sum, map_smul, smul_eq_mul, map_sub, hP, add_sub_add_left_eq_sub] at hh
  calc
    fieldAt m x i = (∑ j ∈ univ.erase i, m j / ‖q j - q i‖ ^ 3 * (x j - x i)) * ‖v‖ ^ 3 := by
      unfold fieldAt
      rw [sum_mul]
      apply sum_congr rfl
      intro j _
      have hd : q j - q i = ((x j - x i : ℝ) : ℂ) * v := by
        rw [h j, h i, Complex.ofReal_sub]; ring
      rw [hd, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, div_mul_eq_div_div]
      have hv' : ‖v‖ ^ 3 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
      field_simp
    _ = _ := by rw [hh]; ring


private def normalized (m : Fin n → ℝ) : Set (Fin n → ℝ) :=
  {x | Function.Injective x ∧ ∀ i, fieldAt m x i = -x i}

private theorem finite_normalized [Nonempty (Fin n)] (hm : ∀ i, 0 < m i) :
    (normalized m).Finite := by
  let code (x : Fin n → ℝ) : Fin n → Fin n → Prop := fun i j => x i < x j
  refine Set.Finite.of_injOn (f := code) (Set.mapsTo_univ _ _) ?_ Set.finite_univ
  intro x hx y hy he
  have ho : ∀ i j, x i < x j ↔ y i < y j :=
    fun i j => Iff.of_eq (congrFun (congrFun he i) j)
  have heq (z : Fin n → ℝ) (hz : z ∈ normalized m) (i : Fin n) :
      fieldAt m z i = (-1 : ℝ) * (z i - 0) := by
    rw [hz.2 i, sub_zero, neg_one_mul]
  funext j
  have hn := fun i => (hm i).le
  exact le_antisymm
    (comparison hn hx.1 ho neg_one_lt_zero (heq x hx) (heq y hy) j)
    (comparison hn hy.1 (fun i k => (ho i k).symm) neg_one_lt_zero (heq y hy) (heq x hx) j)

private theorem rescale [Nontrivial (Fin n)] (hm : ∀ i, 0 < m i)
    {x : Fin n → ℝ} (hi : Function.Injective x) {c l : ℝ}
    (h : ∀ i, fieldAt m x i = l * (x i - c)) :
    ∃ s : ℝ, 0 < s ∧ (fun i => s * x i + -(s * c)) ∈ normalized m := by
  have hn := multiplier_neg hm hi h
  obtain ⟨s, hs, hc⟩ := positive_cube_root (neg_pos.mpr hn)
  refine ⟨s, hs, ?_, ?_⟩
  · intro i j he
    exact hi (mul_left_cancel₀ hs.ne' (add_right_cancel he))
  · intro i
    unfold fieldAt
    rw [lineForce_affine m x i (-(s * c)) hs]
    change fieldAt m x i / s ^ 2 = _
    rw [h, show l = -(s ^ 3) by rw [hc, neg_neg]]
    apply (div_eq_iff (pow_ne_zero _ hs.ne')).2
    ring

end MoultonLine

open MoultonLine

theorem OMA.solution : OMA.R_wpc_smale_6_central_configurations_R3_H2_R1.H1 := by
  classical
  intro n hn m hm
  let _ : Nontrivial (Fin n) := ⟨⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp⟩⟩
  let embed (x : Fin n → ℝ) : Fin n → ℂ := fun i => x i
  refine ⟨(finite_normalized hm).toFinset.image embed, ?_⟩
  rintro q hq ⟨z, v, hv, hl⟩
  choose x hx using hl
  obtain ⟨hi, c, l, hf⟩ := project hq hv hx
  obtain ⟨s, hs, hy⟩ := rescale hm hi hf
  let y (i : Fin n) := s * x i + -(s * c)
  have hy' : embed y ∈ (finite_normalized hm).toFinset.image embed :=
    Finset.mem_image.mpr ⟨y, (finite_normalized hm).mem_toFinset.mpr hy, rfl⟩
  have hsc : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  refine ⟨embed y, hy', v / s, z + (c : ℂ) * v, div_ne_zero hv hsc, ?_⟩
  intro i
  rw [hx i]
  dsimp only [embed, y]
  push_cast
  field_simp
  ring

