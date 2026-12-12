import OMAStatements.S_oeis_a337121

namespace GapBarrier
open OMA.S_oeis_a337121

private theorem factor_bounds {d : ℕ} (h : 0 < d) : 1 ≤ M d ∧ M d ≤ d := by
  refine ⟨le_max_left _ _,max_le (by omega) ?_⟩
  apply Finset.sup_le
  intro p hp
  exact Nat.le_of_mem_primeFactors (Finset.mem_filter.mp hp).1

/-- On one full arithmetic progression the larger summand of any bounded-gap candidate is composite. -/
theorem obstruction (D P : ℕ) (large : 1 < P)
    (progression : P ≡ 1 [MOD 2*(D+1).factorial])
    {x y : ℕ} (lt : y < x) (eq : x+y=P+M (x-y)) (hx : x.Prime) : D < x-y := by
  by_contra! bounded
  obtain ⟨j,hj⟩ := progression.symm.dvd'
  let A := (D+1).factorial*j
  rw [Nat.mul_assoc] at hj
  have pform : P=1+2*A := by dsimp only [A]; omega
  obtain ⟨hm,hM⟩ := factor_bounds (d:=x-y) (by omega)
  let u := x-A
  have hsum : 2*x=P+(x-y)+M (x-y) := by omega
  have hu : 2*u=1+(x-y)+M (x-y) := by dsimp only [u]; omega
  have dF : u ∣ (D+1).factorial := Nat.dvd_factorial (by omega) (by omega)
  have duA : u ∣ A := dvd_mul_of_dvd_left dF j
  have dx : u ∣ x := by
    rw [show x=A+u by dsimp only [u]; omega]
    exact dvd_add duA (dvd_refl _)
  rcases (Nat.dvd_prime hx).mp dx with e|e <;> dsimp only [u] at * <;> omega

/-- Thus every bound on the gap is defeated by arbitrarily large prime inputs. -/
theorem unbounded_prime_inputs (D T : ℕ) : ∃ P : ℕ, P.Prime ∧ T<P ∧
    ∀ x y : ℕ, y<x → x+y=P+M (x-y) → x.Prime → D<x-y := by
  obtain ⟨P,hP,hT,h⟩ := Nat.exists_prime_gt_modEq_one (k:=2*(D+1).factorial) T (by positivity)
  exact ⟨P,hP,hT,fun _ _ lt eq hx => obstruction D P hP.one_lt h lt eq hx⟩

set_option maxHeartbeats 1200000 in
/-- The gap and the smaller summand must simultaneously escape every fixed bound.
Only the larger summand is required to be prime. -/
theorem simultaneous_escape (D T : ℕ) : ∃ P : ℕ, P.Prime ∧ T<P ∧
    ∀ x y : ℕ, y<x → x<P → x+y=P+M (x-y) → x.Prime → D<x-y ∧ D<y := by
  let B := (2*D+2)^2
  obtain ⟨P,hP,hT,h⟩ := Nat.exists_prime_gt_modEq_one (k:=2*(B+1).factorial) T (by positivity)
  refine ⟨P,hP,hT,?_⟩
  intro x y lt xp eq hx
  have far := obstruction B P hP.one_lt h lt eq hx
  have huge : 2*D < B := by unfold B; nlinarith
  refine ⟨by omega,?_⟩
  by_contra! small
  have hm : 1 ≤ M (x-y) := le_max_left _ _
  let d := x-y
  let k := 2*y-M d-1
  have form : P=1+(d+k) := by dsimp only [k,d]; omega
  have kb : 0 < k ∧ k ≤ 2*D := by dsimp only [k,d]; omega
  have db : 2*D < d := by dsimp only [d]; omega
  let g := Nat.gcd d k
  have gd : g ∣ d := Nat.gcd_dvd_left d k
  have gk : g ∣ k := Nat.gcd_dvd_right d k
  have gb := Nat.le_of_dvd kb.1 gk
  have gp : 0 < g := Nat.gcd_pos_of_pos_left k (by omega)
  obtain ⟨t,ht⟩ := gd
  obtain ⟨p,hp,pt⟩ := Nat.exists_prime_and_dvd (n:=t) (by rintro rfl; simp at ht; omega)
  have gpd : g*p ∣ d := by rw [ht]; exact Nat.mul_dvd_mul_left g pt
  have pd : p ∣ d := (dvd_mul_left p g).trans gpd
  have pb : p ≤ D+2 := by
    by_cases pe : p=2
    · omega
    have mp : p ≤ M d := by
      unfold M
      apply le_trans _ (le_max_right _ _)
      exact Finset.le_sup (f:=id) (Finset.mem_filter.mpr ⟨hp.mem_primeFactors pd (by omega),pe⟩)
    dsimp only [d] at mp
    omega
  have bound : g*p ≤ B+1 := by
    have hh := Nat.mul_le_mul (show g ≤ 2*D by omega) pb
    unfold B
    nlinarith
  have div : g*p ∣ (B+1).factorial := Nat.dvd_factorial (Nat.mul_pos gp hp.pos) bound
  obtain ⟨j,hj⟩ := h.symm.dvd'
  have all : g*p ∣ d+k := by
    have e : d+k = 2*(B+1).factorial*j := by omega
    rw [e]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right div 2) j
  have gpk : g*p ∣ k := (Nat.dvd_add_right gpd).mp all
  have gl : g*p ≤ g := Nat.le_of_dvd gp (Nat.dvd_gcd gpd gpk)
  exact (Nat.mul_lt_mul_of_pos_left hp.one_lt gp).not_ge (by simpa using gl)
end GapBarrier
#print axioms GapBarrier.obstruction
#print axioms GapBarrier.unbounded_prime_inputs
#print axioms GapBarrier.simultaneous_escape
