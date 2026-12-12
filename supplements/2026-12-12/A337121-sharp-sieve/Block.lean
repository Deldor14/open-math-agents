import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Nat.Squarefree
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith

namespace A337121Sieve
open Finset
def modProd (T : Finset ℕ) := ∏ q ∈ T,q

private lemma fin_cast (d : ℕ) [NeZero d] (j : Fin d) :
    ZMod.finEquiv d j = ((j:ℕ):ZMod d) := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    apply Fin.ext
    exact (ZMod.val_natCast_of_lt j.isLt).symm

set_option maxHeartbeats 600000 in
/-- Independence of functions on the separate prime residue rings over one full period. -/
theorem crt_sum (T : Finset ℕ) (pr : ∀ q ∈ T, Nat.Prime q) (f : ℕ → ℕ → ℝ) :
    ∑ k ∈ range (modProd T), (∏ q ∈ T, f q (k % q)) =
    ∏ q ∈ T, (∑ k ∈ range q, f q k) := by
  classical
  let a : T → ℕ := fun q => q.val
  let D := ∏ i : T, a i
  have E : D=modProd T := Finset.prod_attach T id
  letI nz (i : T) : NeZero (a i) := ⟨(pr i.val i.property).ne_zero⟩
  letI nzD : NeZero D := ⟨(Finset.prod_pos fun i _ => (pr i.val i.property).pos).ne'⟩
  have co : Pairwise (Function.onFun Nat.Coprime a) := by
    intro i j ij
    exact (Nat.coprime_primes (pr _ i.property) (pr _ j.property)).mpr
      (fun h => ij (Subtype.ext h))
  let e := (ZMod.finEquiv D).toEquiv.trans (ZMod.prodEquivPi a co).toEquiv
  let g (i : T) (z : ZMod (a i)) := f i.val z.val
  have localSum (i : T) : (∑ z : ZMod (a i), g i z) = ∑ n ∈ range (a i), f i.val n := by
    rw [← (ZMod.finEquiv (a i)).toEquiv.sum_comp, ← Fin.sum_univ_eq_sum_range]
    apply Fintype.sum_congr
    intro j
    change f i.val ((ZMod.finEquiv (a i)) j).val = _
    rw [fin_cast,ZMod.val_natCast,Nat.mod_eq_of_lt j.isLt]
  calc
    _ = ∑ j : Fin D, ∏ i : T, g i (e j i) := by
      rw [← E, ← Fin.sum_univ_eq_sum_range]
      apply Fintype.sum_congr
      intro j
      rw [← Finset.prod_attach T (fun q => f q (j.val%q))]
      apply Fintype.prod_congr
      intro i
      change f i.val _ = f i.val (((ZMod.prodEquivPi a co) (ZMod.finEquiv D j) i).val)
      rw [fin_cast, ZMod.prodEquivPi_apply,map_natCast,ZMod.val_natCast]
    _ = ∑ v : ((i : T) → ZMod (a i)), ∏ i, g i (v i) := e.sum_comp (fun v => ∏ i, g i (v i))
    _ = ∏ i : T, ∑ z : ZMod (a i), g i z := (Fintype.prod_sum g).symm
    _ = _ := by simp_rw [localSum]; exact Finset.prod_attach T (fun q : ℕ => ∑ n ∈ range q, f q n)

theorem partial_block {d : ℕ} (pos : 0<d) (f : ℕ → ℝ) (per : ∀ n, f (d+n)=f n)
    (bound : ∀ n, |f n| ≤ 1) (c : ℝ) (mean : ∑ i ∈ range d,f i = d*c)
    (cb : |c| ≤ 1) (N : ℕ) :
    (∑ i ∈ range N,f i) ≤ N*c+2*d := by
  have shift : ∀ k n : ℕ, f (k*d+n)=f n := by
    intro k; induction k with
    | zero => simp
    | succ k ih => intro n; rw [Nat.succ_mul,show k*d+d+n=d+(k*d+n) by omega,per,ih]
  have blocks : ∀ k : ℕ, (∑ i ∈ range (k*d), f i) = (k*d:ℕ)*c := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul,sum_range_add,ih]
      simp_rw [shift]; rw [mean]; push_cast; ring
  let k := N/d
  let r := N%d
  have eqN : N=k*d+r := (Nat.div_add_mod' N d).symm
  have tail : (∑ i ∈ range r, f (k*d+i)) ≤ ∑ _i ∈ range r, (1:ℝ) :=
    sum_le_sum fun i _ => (le_abs_self _).trans (bound _)
  simp at tail
  have rd : (r:ℝ) ≤ d := by exact_mod_cast (Nat.mod_lt N pos).le
  have rc : -(r:ℝ) ≤ (r:ℝ)*c := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp cb).1 (Nat.cast_nonneg r : 0 ≤ (r:ℝ))
    linarith
  rw [eqN,sum_range_add,blocks]
  push_cast
  linarith

end A337121Sieve
