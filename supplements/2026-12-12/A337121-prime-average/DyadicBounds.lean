import DyadicSum
import Neighbors

namespace A337121Sieve
open Finset Real

theorem dyadic_budget {H : ℕ} (h : 0 < H) (S : Finset ℕ) (sub : S ⊆ Icc 1 H)
    (f : ℕ → ℝ) {B : ℝ} (bp : 0≤B)
    (block : ∀ X : ℕ, 0<X → X≤H → (∑ k ∈ (Ico X (2*X)).filter (·∈S),f k) ≤ B) :
    (∑ k ∈ S,f k) ≤ 2*(1+log H)*B := by
  classical
  let J := Nat.log 2 H+1
  obtain ⟨hl,len⟩ := dyadic_length h
  have incl : (Ico 1 (2^J)).filter (·∈S) = S := by
    ext k
    simp only [mem_filter,and_iff_right_iff_imp]
    intro hk
    have := mem_Icc.mp (sub hk)
    exact mem_Ico.mpr ⟨this.1,this.2.trans_lt hl⟩
  let F := fun k => if k∈S then f k else 0
  have row (j) (hj : j∈range J) : (∑ k ∈ Ico (2^j) (2^(j+1)),F k) ≤ B := by
    have le : 2^j ≤ H := Nat.pow_le_of_le_log h.ne' (by have := mem_range.mp hj;dsimp [J] at this;omega)
    dsimp [F];rw [←sum_filter,pow_succ,mul_comm (2^j)]
    exact block _ (by positivity) le
  have total := sum_le_sum row
  rw [←dyadic_sum,sum_const,card_range,nsmul_eq_mul] at total
  dsimp [F] at total
  rw [←sum_filter,incl] at total
  exact total.trans (mul_le_mul_of_nonneg_right len bp)

lemma multiplicity_in_block {p X k : ℕ} (xp : 0 < X) (left : X ≤ k) (right : k ≤ p) :
    ((p/k+1:ℕ):ℝ) ≤ 2*(p:ℝ)/X := by
  have kp := xp.trans_le left
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  have xr : (0:ℝ)<X := by exact_mod_cast xp
  have a : (1:ℝ) ≤ (p:ℝ)/k := (one_le_div kr).mpr (by exact_mod_cast right)
  have b : (p:ℝ)/k ≤ (p:ℝ)/X := div_le_div_of_nonneg_left (Nat.cast_nonneg _) xr (by exact_mod_cast left)
  push_cast
  rw [mul_div_assoc]
  linarith only [Nat.cast_div_le (α:=ℝ) (m:=p) (n:=k),a,b]

theorem large_average : ∃ C : ℝ, 0<C ∧ ∀ {p H : ℕ}, p.Prime → 2≤H → H≤p →
    (∑ k ∈ Icc 2 H,((p/k+1:ℕ):ℝ)*penalty (30*p*k*(k+1)*(k-1))) ≤
      C*(p:ℝ)*(1+log H) := by
  let A := 8*divisorWeight 14 30
  have a : 0<A := mul_pos (by norm_num) (divisor_weight_pos (by norm_num) _)
  let w := divisorWeight 1024
  have nn (n) : 0≤w n := (divisor_weight_pos (by norm_num) _).le
  refine ⟨36*A*exp 1024,by positivity,?_⟩
  intro p H pr hH Hp
  let S := Icc 2 H
  let f := fun k : ℕ => ((p/k+1:ℕ):ℝ)*penalty (30*p*k*(k+1)*(k-1))
  let B := 18*(p:ℝ)*A*exp 1024
  have b : 0≤B := by dsimp [B];positivity
  have block (X) (xp : 0<X) (_ : X≤H) : (∑ k ∈ (Ico X (2*X)).filter (·∈S),f k) ≤ B := by
    let T := (Ico X (2*X)).filter (·∈S)
    let g := fun k : ℕ => w (k-1)+w k+w (k+1)
    have gr (k) : 0≤g k := by exact add_nonneg (add_nonneg (nn _) (nn _)) (nn _)
    let M := (2*(p:ℝ)/X)*A
    have mp : 0≤M := by dsimp [M];positivity
    have row (k) (hk : k∈T) : f k ≤ M*g k := by
      obtain ⟨hkx,hks⟩ := mem_filter.mp hk
      obtain ⟨lo,hi⟩ := mem_Icc.mp hks
      have u := multiplicity_in_block xp (mem_Ico.mp hkx).1 (hi.trans Hp)
      have v := large_penalty pr lo
      exact (mul_le_mul u v (penalty_nonneg _) (by positivity)).trans_eq (by dsimp [g,M,w,A];ring)
    have inc : T ⊆ (Ico X (2*X)).filter (2≤·) := fun k hk =>
      mem_filter.mpr ⟨(mem_filter.mp hk).1,(mem_Icc.mp (mem_filter.mp hk).2).1⟩
    have full := translated_block (X:=X) nn (mean_weight (by norm_num : (0:ℝ)≤1024))
    have cap := (sum_le_sum_of_subset_of_nonneg inc (fun k _ _ => gr k)).trans full
    have r := sum_le_sum row
    rw [←mul_sum] at r
    have xn : (X:ℝ)≠0 := by exact_mod_cast xp.ne'
    apply r.trans ((mul_le_mul_of_nonneg_left cap mp).trans_eq ?_)
    dsimp [M,B];field_simp;ring
  have z := dyadic_budget (by omega : 0<H) S (Icc_subset_Icc (by decide : 1≤2) le_rfl) f b block
  exact z.trans_eq (by dsimp [B];ring)

end A337121Sieve
