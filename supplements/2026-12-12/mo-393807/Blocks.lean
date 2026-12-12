import Cube
import Ranks
open Finset Real
namespace Recovery

variable {k n : ℕ}

def toggle (s : Finset (Fin k)) (x : Cube k) : Cube k :=
  fun i => if i ∈ s then !(x i) else x i

lemma flip_twice (s : Finset (Fin k)) : Function.Involutive (toggle s) := by
  intro x
  funext t
  by_cases ht : t ∈ s <;> simp [toggle,ht]

lemma transport_one (Z : Cube k → Fin n → ℝ) (i : Fin n) (s : Finset (Fin k)) (h : Cube k)
    (step : ∀ x : Cube k, (∀ t ∈ s, x t = h t) →
      ∀ l, Z (toggle s x) l - Z x l = if i = l then 1 else 0) :
    ∑ x, hit s h x * rank Z i (· ≤ ·) x ≤
    ∑ x, hit s (fun t => !(h t)) x * rank Z i (· < ·) x := by
  let e : Cube k ≃ Cube k := (flip_twice s).toPerm
  rw [← Equiv.sum_comp e (fun x => hit s (fun t => !(h t)) x * rank Z i (· < ·) x)]
  apply sum_le_sum
  intro x _
  change _ ≤ hit _ _ (toggle s x) * rank Z i _ (toggle s x)
  by_cases hx : ∀ t ∈ s, x t = h t
  · have hy : ∀ t ∈ s, toggle s x t = !(h t) := fun t ht => by simp [toggle,ht,hx t ht]
    rw [hit,hit,if_pos hx,if_pos hy,one_mul,one_mul]
    apply rank_shift
    · intro l hl
      have ne : i ≠ l := by omega
      exact sub_eq_zero.mp (by simpa [ne] using step x hx l)
    · have h' := step x hx i
      rw [if_pos rfl] at h'
      linarith
  · rw [hit,if_neg hx,zero_mul]
    apply mul_nonneg _ (rank_unit _ _ _ _).1
    unfold hit
    split <;> norm_num

def digit (b : Bool) : ℝ := if b then 1 else 0

noncomputable def output (C : Fin n → Fin k → ℝ) (x : Cube k) (i : Fin n) : ℝ :=
  ∑ t, C i t * digit (x t)

noncomputable def support (a : Fin k → ℝ) : Finset (Fin k) := univ.filter fun t => a t ≠ 0

lemma arrange (a : Fin n → Fin k → ℝ)
    (ternary : ∀ j t, a j t = -1 ∨ a j t = 0 ∨ a j t = 1)
    (unique : ∀ j l t, a j t ≠ 0 → a l t ≠ 0 → j = l) :
    ∃ h : Cube k, ∀ j (x : Cube k), (∀ t ∈ support (a j), x t = h t) →
      ∀ t, digit (toggle (support (a j)) x t) - digit (x t) = a j t := by
  classical
  refine ⟨fun t => decide (∃ j, a j t = -1), ?_⟩
  intro j x hx t
  by_cases ht : t ∈ support (a j)
  · have ne := (mem_filter.mp ht).2
    rw [toggle,if_pos ht,hx t ht]
    rcases ternary j t with e|e|e
    · have ex : ∃ l, a l t = -1 := ⟨j,e⟩
      simp [digit,ex,e]
    · exact (ne e).elim
    · have ex : ¬∃ l, a l t = -1 := by
        rintro ⟨l,hl⟩
        have := unique j l t ne (by rw [hl]; norm_num)
        subst l
        linarith
      simp [digit,ex,e]
  · have e : a j t = 0 := by simpa [support] using ht
    simp [toggle,ht,e]
end Recovery
