import DyadicBounds
import WindowMean
namespace A337121Sieve
open Finset Real

theorem small_penalty_prime {p m : ℕ} (hm : m.Prime) :
    penalty (30*m*(p+m)) ≤ (8*divisorWeight 14 30)*divisorWeight 14 (p+m) := by
  have mp := hm.pos
  have nn (n) := (divisor_weight_pos (by norm_num : (0:ℝ)≤14) n).le
  have u := weight_mul (C:=14) (by norm_num) (by decide : 0<30) mp
  have v := u.trans (mul_le_mul_of_nonneg_left (prime_weight_bound hm) (nn _))
  rw [mul_comm _ 8] at v
  exact (penalty_le_weight _).trans ((weight_mul (by norm_num) (by positivity) (by omega)).trans
    (mul_le_mul_of_nonneg_right v (nn _)))

noncomputable def indexCost (p m : ℕ) := ((p/m+1:ℕ):ℝ)*log (2*(m:ℝ))*penalty (30*m*(p+m))

theorem far_index : ∃ U : ℕ, ∃ C : ℝ, 0<C ∧ ∀ {p H T : ℕ}, 2≤H → H≤p →
    U≤T → (log (8*(p:ℝ)))^56 ≤ T →
    (∑ m ∈ H.primesLE.filter (T<·), indexCost p m) ≤ C*(p:ℝ)*(1+log H) := by
  classical
  obtain ⟨U,B,bp,win⟩ := shifted_prime_window
  let A := 8*divisorWeight 14 30
  have ap : 0<A := mul_pos (by norm_num) (divisor_weight_pos (by norm_num) _)
  refine ⟨U,16*A*B,by positivity,?_⟩
  intro p H T hh hp ut lt
  let S := H.primesLE.filter (T<·)
  have incl : S ⊆ Icc 1 H := fun m hm => by
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hm).1
    exact mem_Icc.mpr ⟨pr.pos,le⟩
  have block (X) (xp : 0<X) (xh : X≤H) :
      (∑ m ∈ (Ico X (2*X)).filter (·∈S),indexCost p m) ≤ 8*(p:ℝ)*A*B := by
    let V := (Ico X (2*X)).filter (·∈S)
    by_cases large : T≤2*X
    · have hwin := win (p:=p) (X:=2*X) (ut.trans large) (hh.trans hp) (by omega) (lt.trans (by exact_mod_cast large))
      have xreal : (0:ℝ)<X := by exact_mod_cast xp
      let M := (2*(p:ℝ)/X)*(2*log ((2*X:ℕ):ℝ))*A
      have lg : 0≤log ((2*X:ℕ):ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤2*X by omega))
      have mn : 0≤M := by dsimp [M];positivity
      have subset : V ⊆ (2*X).primesLE := fun m hm => by
        obtain ⟨hx,hs⟩ := mem_filter.mp hm
        exact Nat.mem_primesLE.mpr ⟨(mem_Ico.mp hx).2.le,(Nat.mem_primesLE.mp (mem_filter.mp hs).1).2⟩
      have row (m) (hm : m∈V) : indexCost p m ≤ M*divisorWeight 14 (p+m) := by
        obtain ⟨hx,hs⟩ := mem_filter.mp hm
        obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp (mem_filter.mp hs).1
        obtain ⟨low,high⟩ := mem_Ico.mp hx
        have mult := multiplicity_in_block xp low (le.trans hp)
        have logcap : log (2*(m:ℝ)) ≤ 2*log ((2*X:ℕ):ℝ) := by
          have a : 2*m ≤ (2*X)^2 := by nlinarith only [high,Nat.mul_le_mul_right (2*X) (show 2≤2*X by omega)]
          have z := Real.log_le_log (by have := pr.pos;positivity : 0<2*(m:ℝ)) (by exact_mod_cast a : 2*(m:ℝ) ≤ ((2*X:ℕ):ℝ)^2)
          simpa using z
        have nn : 0≤log (2*(m:ℝ)) := Real.log_nonneg (by exact_mod_cast (show 1≤2*m by have := pr.pos;omega))
        have r := mul_le_mul (mul_le_mul mult logcap nn (by positivity)) (small_penalty_prime (p:=p) pr) (penalty_nonneg _) (by positivity)
        exact r.trans_eq (by dsimp [M,A];ring)
      have cap := sum_le_sum_of_subset_of_nonneg (f:=fun m => divisorWeight 14 (p+m)) subset (fun m _ _ => (divisor_weight_pos (by norm_num) _).le)
      have sum := sum_le_sum row
      rw [←mul_sum] at sum
      apply sum.trans ((mul_le_mul_of_nonneg_left cap mn).trans ?_)
      calc _ = (4*(p:ℝ)/X*A)*((∑ m ∈ (2*X).primesLE,divisorWeight 14 (p+m))*log ((2*X:ℕ):ℝ)) := by dsimp [M];ring
           _ ≤ (4*(p:ℝ)/X*A)*(B*((2*X:ℕ):ℝ)) := mul_le_mul_of_nonneg_left hwin (by positivity)
           _ = _ := by push_cast;field_simp;ring
    · have empty : V=∅ := eq_empty_iff_forall_notMem.mpr (fun m hm => by
        obtain ⟨hx,hs⟩ := mem_filter.mp hm
        have := (mem_Ico.mp hx).2
        have := (mem_filter.mp hs).2
        omega)
      change (∑ m ∈ V,_) ≤ _
      rw [empty,sum_empty];positivity
  have z := dyadic_budget (by omega : 0<H) S incl (indexCost p) (by positivity) block
  exact z.trans_eq (by ring)
end A337121Sieve
