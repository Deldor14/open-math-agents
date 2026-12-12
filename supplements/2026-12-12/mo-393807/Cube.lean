import Moments
open Finset Real
namespace Recovery

abbrev Cube (k : ℕ) := Fin k → Bool
variable {k n : ℕ}

noncomputable def hit (s : Finset (Fin k)) (h : Cube k) (x : Cube k) : ℝ :=
  if ∀ t ∈ s, x t = h t then 1 else 0

noncomputable def mass (s : Finset (Fin k)) : ℝ := ((2:ℝ)^s.card)⁻¹

lemma cube_size (k : ℕ) : (Fintype.card (Cube k) : ℝ) = 2^k := by
  simp [Cube]

lemma mass_pos (s : Finset (Fin k)) : 0 < mass s := by unfold mass; positivity

lemma mean_hit (s : Finset (Fin k)) (h : Cube k) :
    ∑ x, hit s h x = (Fintype.card (Cube k) : ℝ) * mass s := by
  let sets := fun i : Fin k => if i ∈ s then ({h i} : Finset Bool) else univ
  have E : univ.filter (fun x : Cube k => ∀ t ∈ s, x t = h t) = Fintype.piFinset sets := by
    ext x
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset]
    constructor
    · intro hx i
      by_cases hi : i ∈ s
      · simp [sets,hi,hx i hi]
      · simp [sets,hi]
    · intro hx i hi
      simpa [sets,hi] using hx i
  have C : (Fintype.piFinset sets).card = 2^(k-s.card) := by
    rw [Fintype.card_piFinset, ← prod_filter_mul_prod_filter_not univ (· ∈ s)]
    have e : univ.filter (fun i => i ∈ s) = s := by ext; simp
    rw [e]
    have left : ∏ i ∈ s, (sets i).card = 1 :=
      prod_eq_one fun i hi => by simp [sets,hi]
    rw [left,one_mul]
    have e' : univ.filter (fun i => i ∉ s) = sᶜ := by ext; simp
    rw [e']
    calc
      _ = ∏ _i ∈ sᶜ, (2:ℕ) := prod_congr rfl fun i hi => by
        simp [sets,mem_compl.mp hi]
      _ = _ := by simp [Finset.card_compl]
  unfold hit mass
  rw [← sum_filter,E,sum_const,C,nsmul_eq_mul, mul_one,cube_size]
  push_cast
  rw [← div_eq_mul_inv, eq_div_iff (by positivity), ← pow_add,
    Nat.sub_add_cancel (by simpa using card_le_univ s)]

lemma trials (S : Fin n → Finset (Fin k)) (h : Cube k)
    (dis : ∀ j l, j ≠ l → Disjoint (S j) (S l)) :
    Trials (fun j => hit (S j) h) (fun j => mass (S j)) where
  mean j := mean_hit _ _
  bit j x := by unfold hit; split <;> norm_num
  pair j l ne := by
    have pair : ∀ x, hit (S j) h x * hit (S l) h x = hit (S j ∪ S l) h x := by
      intro x
      simp only [hit,forall_mem_union]
      split <;> split <;> simp_all
    simp_rw [pair]
    rw [mean_hit]
    simp [mass,card_union_of_disjoint (dis j l ne),pow_add,mul_comm]
end Recovery
