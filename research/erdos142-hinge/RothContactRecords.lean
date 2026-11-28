import Mathlib

namespace Erdos142ContactRecords

/-- On a contact the height n/r is the new running maximum. The previous
    height is at least (n-1)/r, also when the rank has just increased. -/
theorem fractional_step {n r u : ℝ} (hn : 1 < n) (hr : 0 < r)
    (prev : (n-1)/r ≤ u) (contact : u ≤ n/r) :
    0 ≤ 1-r*(n/r-u) ∧ 1-r*(n/r-u) ≤ 1 ∧
      1 ≤ (n/(n-1))*(u/(n/r)) ∧ (n/(n-1))*(u/(n/r)) ≤ n/(n-1) := by
  have n0 : 0 < n := by linarith
  have lo := (div_le_iff₀ hr).mp prev
  have hi := (le_div_iff₀ hr).mp contact
  have dn : 0 < n-1 := by linarith
  have nr : 0 < n/r := div_pos n0 hr
  constructor
  · field_simp; nlinarith
  constructor
  · field_simp; nlinarith
  constructor
  · field_simp; nlinarith
  · exact (mul_le_mul_of_nonneg_left ((div_le_one nr).mpr contact) (div_nonneg n0.le dn.le)).trans_eq (mul_one _)

/-- With the running reciprocal density strictly above one, the new rank is
    reconstructible at a contact from the preceding height. -/
theorem recover_at_contact {n : ℕ} {r : ℤ} {u : ℝ} (hu : 1 < u)
    (lower : (n:ℝ)-1 ≤ u*r) (upper : u*r ≤ n) : ⌊(n:ℝ)/u⌋=r := by
  have up : 0 < u := by linarith
  apply Int.floor_eq_iff.mpr
  constructor
  · apply (le_div_iff₀ up).mpr; nlinarith
  · apply (div_lt_iff₀ up).mpr; nlinarith

/-- The two elementary envelope bounds imply a finite contact count
    whenever the rank loses density between N and 2N. -/
theorem dyadic_charge {N a c r v u w : ℝ}
    (hn : 0<N) (ha : 0<a) (hc : 0≤c) (hr : 0<r) (hv : 0<v)
    (_hu : 0<u) (coarse : r*u ≤ N+a) (endpt : 2*N ≤ w*v)
    (change : a*(w-u) ≤ u*c) :
    a*(1-v/(2*r)-a/N) ≤ c := by
  have key : 2*N*r*a ≤ v*(N+a)*(a+c) := by
    have e1 := mul_le_mul_of_nonneg_right endpt (mul_nonneg hr.le ha.le)
    have e2 := mul_le_mul_of_nonneg_left change (mul_nonneg hr.le hv.le)
    have e3 := mul_le_mul_of_nonneg_right coarse (mul_nonneg hv.le (add_nonneg ha.le hc))
    linarith only [e1,e2,e3]
  by_contra! bad
  have dpos : 0 < 1-v/(2*r)-a/N := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos ha.le h]
  let d := 1-v/(2*r)
  have deq : 2*r*(1-d)=v := by dsimp [d]; field_simp; ring
  have e : 1-(1-d)*(1+a/N) ≥ d-a/N := by
    have : 0≤d := by dsimp [d]; linarith [div_nonneg ha.le hn.le]
    nlinarith [mul_nonneg this (div_nonneg ha.le hn.le)]
  have e' : (1-d)*(1+a/N) ≤ 1 := by
    change 0 < d-a/N at dpos
    linarith
  have base : a ≤ ((1-d)*(1+a/N))*(a+c) := by
    have ident : (2*N*r)*(((1-d)*(1+a/N))*(a+c)) = v*(N+a)*(a+c) := by
      rw [← deq]; field_simp [ne_of_gt hn]
    apply (le_of_mul_le_mul_left (a:=2*N*r) _ (by positivity))
    rw [ident]; exact key
  have cc := mul_le_mul_of_nonneg_right e' hc
  nlinarith [mul_le_mul_of_nonneg_left e ha.le]

#print axioms fractional_step
#print axioms recover_at_contact
#print axioms dyadic_charge
end Erdos142ContactRecords
