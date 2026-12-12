import Three
open Finset Real
namespace Recovery

open scoped Classical
variable {Ω : Type} {n : ℕ}

lemma lo_total (s : Finset Ω) (f : Ω → ℝ) (x : Ω) :
    ∑ y ∈ s, lo (f x) (f y) =
      3 * ((s.filter (fun y => f y < f x)).card : ℝ) - s.card := by
  calc
    _ = ∑ y ∈ s, (3 * (if f y < f x then (1:ℝ) else 0) - 1) := by
      apply sum_congr rfl
      intro y _
      unfold lo
      split <;> norm_num
    _ = _ := by rw [sum_sub_distrib,← mul_sum,← sum_filter]; simp

lemma hi_total (s : Finset Ω) (f : Ω → ℝ) (x : Ω) :
    ∑ y ∈ s, hi (f x) (f y) =
      3 * ((s.filter (fun y => f y ≤ f x)).card : ℝ) - 2*s.card := by
  calc
    _ = ∑ y ∈ s, (3 * (if f y ≤ f x then (1:ℝ) else 0) - 2) := by
      apply sum_congr rfl
      intro y _
      unfold hi
      split <;> norm_num
    _ = _ := by rw [sum_sub_distrib,← mul_sum,← sum_filter]; simp [mul_comm]

lemma energy [Fintype Ω] (Z : Ω → Fin n → ℝ) (i : Fin n) :
    ∑ x, ((3*rank Z i (· < ·) x-1)^2 + (3*rank Z i (· ≤ ·) x-2)^2) ≤
      (Fintype.card Ω : ℝ) * 2 := by
  let key := fiber Z i.val
  let f := fun x => Z x i
  have H : ∀ x ∈ univ, key x ∈ univ.image key := fun _ h => mem_image_of_mem key h
  have E : ∑ _x : Ω, (2:ℝ) = (Fintype.card Ω : ℝ) * 2 := by simp
  rw [← E, ← sum_fiberwise_of_maps_to H, ← sum_fiberwise_of_maps_to H (fun _ => (2:ℝ))]
  apply sum_le_sum
  intro s hs
  obtain ⟨a,_,rfl⟩ := mem_image.mp hs
  have iff' (x : Ω) : key x = key a ↔ x ∈ key a := by
    constructor
    · intro h
      rw [← h]
      exact (mem_fiber Z _ _ _).mpr fun _ _ => rfl
    · intro h
      have ha := (mem_fiber Z _ _ _).mp h
      ext z
      unfold key
      rw [mem_fiber,mem_fiber]
      exact ⟨fun hz j hj => (hz j hj).trans (ha j hj),
        fun hz j hj => (hz j hj).trans (ha j hj).symm⟩
  have eq : univ.filter (fun x => key x = key a) = key a := by ext x; simp [iff']
  rw [eq, sum_const, nsmul_eq_mul]
  have pos : 0 < ((key a).card : ℝ) := count_pos Z _ _
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos pos)
  rw [mul_sum]
  refine le_trans (b := ∑ x ∈ key a, ((∑ y ∈ key a, lo (f x) (f y))^2 +
      (∑ y ∈ key a, hi (f x) (f y))^2)) (sum_le_sum ?_) ?_
  · intro x hx
    rw [lo_total,hi_total]
    unfold rank
    rw [show fiber Z i x = key a from (iff' x).mpr hx]
    change _ ≤ (3 * ((Finset.filter (fun y => Z y i < Z x i) (key a)).card : ℝ) - _)^2 +
      (3 * ((Finset.filter (fun y => Z y i ≤ Z x i) (key a)).card : ℝ) - _)^2
    field_simp
    exact le_of_eq (by ring)
  · exact (triple_sum (key a) f).trans (le_of_eq (by ring))
end Recovery
