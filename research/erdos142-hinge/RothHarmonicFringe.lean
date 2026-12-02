import RothContactFlatWindows

open Finset Erdos142ContactCount Erdos142DyadicContactGaps Erdos142ContactFlatWindows
namespace Erdos142HarmonicFringe

private theorem positive {n : ℕ} (h : 0<n) : (0:ℝ)<rothNumberNat n := by
  have free : ThreeAPFree (↑({0} : Finset ℕ) : Set ℕ) := by simp
  have one : 1≤rothNumberNat n := free.le_rothNumberNat {0}
    (by intro i hi; simp only [mem_singleton] at hi; omega) (by decide)
  exact_mod_cast (show 0<rothNumberNat n by omega)

/-- Near and noncontact sites in one rank fiber occupy an interval whose
relative diameter is strictly less than a/r. -/
theorem diameter {a : ℝ} {x b : ℕ} (xp : 0<x) (xb : x≤b)
    (same : rothNumberNat x = rothNumberNat b) (near : Near a x) (off : ¬Contact b) :
    ((b:ℝ)-x)*rothNumberNat x < a*x := by
  have bp : 0<b := by omega
  have rp := positive xp
  have rb := positive bp
  have fail : ¬Near 0 b := by
    intro nz
    have le := (near_iff (a:=0) (by norm_num) bp).mp nz
    apply off
    apply (contact_iff_zero bp).mpr
    have sign := excess_nonneg bp
    by_contra! nonzero
    have gt : 0 < excess b := lt_of_le_of_ne sign (Ne.symm nonzero)
    nlinarith only [le,mul_pos gt rb]
  unfold Near at fail
  push Not at fail
  obtain ⟨i,ip,ib,strict⟩ := fail
  simp only [add_zero] at strict
  have bench : (b:ℝ)*rothNumberNat i < i*rothNumberNat b := by
    apply lt_of_mul_lt_mul_right (a:=(rothNumberNat b:ℝ)) _ rb.le
    nlinarith only [strict]
  have ix : i≤x := by
    by_contra! h
    have lo := rothNumberNat.mono h.le
    rw [same] at lo
    have wrong := Nat.mul_le_mul ib lo
    exact (not_lt_of_ge (by exact_mod_cast wrong)) bench
  have cmp := near i ip ix
  rw [← same] at bench
  have gap := mul_lt_mul_of_pos_right bench rp
  have pi := positive ip
  apply lt_of_mul_lt_mul_right (a:=(rothNumberNat i:ℝ)) _ pi.le
  nlinarith only [gap,cmp]

theorem fiber {a : ℝ} (S : Finset ℕ) (ne : S.Nonempty) {r : ℕ}
    (hr : 0<r) (spec : ∀ n ∈ S, 0<n ∧ rothNumberNat n=r ∧ Near a n ∧ ¬Contact n) :
    ∑ n ∈ S, (1:ℝ)/n ≤ 1/(S.min' ne:ℝ) + a/r := by
  let x := S.min' ne
  let b := S.max' ne
  obtain ⟨xp,rx,hx,_⟩ := spec x (min'_mem _ _)
  obtain ⟨_,rb,_,nb⟩ := spec b (max'_mem _ _)
  have incl : S ⊆ Icc x b := fun i hi => mem_Icc.mpr ⟨min'_le _ _ hi,le_max' _ _ hi⟩
  have ncap := card_le_card incl
  rw [Nat.card_Icc] at ncap
  have xb : x≤b := min'_le S b (max'_mem _ _)
  have cap : (S.card:ℝ) ≤ (b:ℝ)-x+1 := by exact_mod_cast (show (S.card:ℤ) ≤ (b:ℤ)-x+1 by omega)
  have diam := diameter xp xb (rx.trans rb.symm) hx nb
  rw [rx] at diam
  have xreal : (0:ℝ)<x := by exact_mod_cast xp
  have rreal : (0:ℝ)<r := by exact_mod_cast hr
  have sum : ∑ n ∈ S,(1:ℝ)/n ≤ ∑ _n ∈ S,(1:ℝ)/x := sum_le_sum (fun n mem =>
    one_div_le_one_div_of_le xreal (by exact_mod_cast min'_le S n mem))
  apply sum.trans
  rw [sum_const,nsmul_eq_mul]
  change (S.card:ℝ)*(1/x) ≤ 1/x + a/r
  field_simp [xreal.ne',rreal.ne']
  nlinarith only [mul_le_mul_of_nonneg_right cap rreal.le,diam]

end Erdos142HarmonicFringe
#print axioms Erdos142HarmonicFringe.diameter
#print axioms Erdos142HarmonicFringe.fiber
