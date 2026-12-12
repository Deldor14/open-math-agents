import PointwiseCap

namespace A337121Upper
open Filter Topology OMA.S_oeis_a337121

private theorem next_grows (p : ℕ) (hp : 0 < p) : p < nextPrime p := by
  obtain ⟨q,hq,gt,le⟩ := Nat.exists_prime_lt_and_le_two_mul p hp.ne'
  unfold nextPrime
  cases eq : (List.range (2*p+2)).find? (fun v => decide (p<v ∧ v.Prime)) with
  | none =>
    have bad := (List.find?_eq_none.mp eq) q (List.mem_range.mpr (by omega))
    simp [gt,hq] at bad
  | some v =>
    have hit := List.find?_some eq
    exact (of_decide_eq_true hit).1

private theorem index_grows : Tendsto pr atTop atTop := by
  have lower (n : ℕ) : n+2 ≤ prime0 n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change n+1+2 ≤ nextPrime (prime0 n)
      have := next_grows (prime0 n) (by omega)
      omega
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (b+1)] with n hn
  unfold pr
  exact le_trans (by omega) (lower (n-1))

theorem oeis_sublinear : Tendsto (fun n : ℕ => (a n:ℝ)/pr n) atTop (𝓝 0) :=
  sublinear.comp index_grows

theorem oeis_upper : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
    (a n:ℝ)*Real.log (pr n) ≤ C*(pr n)*Real.log (Real.log (pr n)) := by
  obtain ⟨C,h,e⟩ := pointwise_cap
  exact ⟨C,h,index_grows.eventually e⟩

end A337121Upper
#print axioms A337121Upper.oeis_upper
#print axioms A337121Upper.oeis_sublinear
