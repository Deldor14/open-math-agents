import PrimeIndices
import LogCutoff
import Aggregate

namespace A337121Sieve
open Finset Real

theorem small_average : ∃ C : ℝ, 0<C ∧ ∀ {p H Y : ℕ}, 2≤H → H≤p → 2≤Y →
    log ((30*(p+1)^4:ℕ):ℝ) ≤ Y → 1≤log p → log Y≤16*(1+log (log p)) →
    (∑ m ∈ insert 1 H.primesLE, indexCost p m) ≤ C*(p:ℝ)*log p := by
  classical
  obtain ⟨U,F,fp,far⟩ := far_index
  obtain ⟨D,dp,cutoff⟩ := polylog_cutoff U
  obtain ⟨K,kp,hk⟩ := clipped_inverse
  let E := (17*K)^3*exp (6/log 2)
  have ep : 0<E := by dsimp [E];positivity
  refine ⟨10*D*E*(24*exp 1)+2*F,by positivity,?_⟩
  intro p H Y hh hp yy cut lp ly
  obtain ⟨T,tt,ut,tl,tlog⟩ := cutoff lp
  let L := 1+log (log p)
  have ll : 1≤L := by dsimp [L];linarith [log_nonneg lp]
  have lpos : 0<L := by linarith
  have yp : 0<(Y:ℝ) := by exact_mod_cast (show 0<Y by omega)
  have cap := hk (m:=Y) (W:=Y) (by omega) yy
  rw [min_self,Real.log_mul (by norm_num) yp.ne'] at cap
  have cap' : (primeProd Y)⁻¹ ≤ K*(17*L) := cap.trans (mul_le_mul_of_nonneg_left (by
    change log Y≤16*L at ly;linarith [Real.log_two_lt_d9]) kp.le)
  let R := min H T
  have rr : 2≤R := le_min hh tt
  let I := insert 1 H.primesLE
  let A := I.filter (·≤T)
  have inc : A ⊆ insert 1 R.primesLE := fun m hm => by
    obtain ⟨hi,le⟩ := mem_filter.mp hm
    rcases mem_insert.mp hi with rfl|hs
    · exact mem_insert_self ..
    · obtain ⟨h,pr⟩ := Nat.mem_primesLE.mp hs
      exact mem_insert_of_mem (Nat.mem_primesLE.mpr ⟨le_min h le,pr⟩)
  let g := fun m : ℕ => ((p/m+1:ℕ):ℝ)*log (2*(m:ℝ))
  have gn {m : ℕ} (hm : 0 < m) : 0≤g m := mul_nonneg (by positivity)
    (log_nonneg (by exact_mod_cast (show 1≤2*m by omega)))
  have ip {m : ℕ} (hm : m∈insert 1 R.primesLE) : 0 < m ∧ m≤p := by
    rcases mem_insert.mp hm with rfl|hs
    · omega
    · obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hs
      exact ⟨pr.pos,le.trans ((min_le_left ..).trans hp)⟩
  have row (m) (hm : m∈A) : indexCost p m ≤ (E*L^3)*g m := by
    obtain ⟨mp,ml⟩ := ip (inc hm)
    have pos : 0<30*m*(p+m) := by positivity
    have le : 30*m*(p+m)≤30*(p+1)^4 := by
      calc _ ≤ 30*p*(p+p) := by gcongr
           _ ≤ _ := by nlinarith only [sq_nonneg p,Nat.zero_le (p^3),Nat.zero_le (p^4)]
    have pen := penalty_cutoff pos yy ((Real.log_le_log (by exact_mod_cast pos) (Nat.cast_le.mpr le)).trans cut)
    have pw := pow_le_pow_left₀ (inv_nonneg.mpr (prod_pos' _).le) cap' 3
    have rat : penalty (30*m*(p+m)) ≤ E*L^3 := pen.trans ((mul_le_mul_of_nonneg_right pw (exp_nonneg _)).trans_eq (by dsimp [E];ring))
    exact (mul_le_mul_of_nonneg_left rat (gn mp)).trans_eq (mul_comm ..)
  have pre := (sum_le_sum_of_subset_of_nonneg (f:=g) inc (fun m hm _ => gn (ip hm).1)).trans
    (small_index rr ((min_le_left ..).trans hp))
  have rp : (0:ℝ)<R := by exact_mod_cast (show 0<R by omega)
  have logR : log (2*(R:ℝ)) ≤ D*L := (Real.log_le_log (by positivity)
    (by exact_mod_cast (show 2*R ≤ 2*T from Nat.mul_le_mul_left _ (min_le_right ..)))).trans tlog
  have pre' := pre.trans (mul_le_mul_of_nonneg_left logR (by positivity))
  have sr := sum_le_sum row
  rw [←mul_sum] at sr
  have near : (∑ m ∈ A,indexCost p m) ≤ (10*D*E)*(p:ℝ)*((24*exp 1)*log p) := by
    apply sr.trans ((mul_le_mul_of_nonneg_left pre' (by positivity)).trans ?_)
    calc _ = (10*D*E)*(p:ℝ)*L^4 := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (log_fourth_absorb lp) (by positivity)
  have farEq : I.filter (fun m => ¬m≤T)=H.primesLE.filter (T<·) := by
    ext m;simp only [I,mem_filter,mem_insert,not_le];constructor
    · rintro ⟨h,ht⟩;exact ⟨h.resolve_left (by omega),ht⟩
    · rintro ⟨h,ht⟩;exact ⟨Or.inr h,ht⟩
  have fr := far hh hp ut tl
  have hr : 1+log H ≤ 2*log p := by
    have hr : 0<(H:ℝ) := by exact_mod_cast (show 0<H by omega)
    linarith [Real.log_le_log hr (Nat.cast_le.mpr hp)]
  change (∑ m ∈ I,_) ≤ _
  rw [←sum_filter_add_sum_filter_not I (·≤T),farEq]
  exact (add_le_add near (fr.trans (mul_le_mul_of_nonneg_left hr (by positivity)))).trans_eq (by ring)
end A337121Sieve
