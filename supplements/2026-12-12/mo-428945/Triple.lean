import Row
import Guard
open OMA.S_mo_428945 Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Six
open Classical
variable {S D : Finset Space} {a b c x y w : Space}


lemma length3 (h : Cluster S D) (ha : a ∈ D) (hb : b ∈ D) (hc : c ∈ D) :
    ‖a+b+c‖^2 = 3 + 2*(⟪a,b⟫ + ⟪a,c⟫ + ⟪b,c⟫) := by
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_left,h.unit _ ha,h.unit _ hb,h.unit _ hc]
  ring

theorem triple : TripleBound := by
  intro S D h a ha b hb c hc
  by_contra! deny
  have ab : a ≠ -b := by
    intro e
    simpa [e,h.unit c hc] using deny.2
  have ac : a ≠ -c := by
    intro e
    have r : a+b+c = b := by rw [e]; abel
    simpa [r,h.unit b hb] using deny.2
  have bc : b ≠ -c := by
    intro e
    simpa [e,add_assoc,h.unit a ha] using deny.2
  have ab' := lower h ha hb ab
  have ac' := lower h ha hc ac
  have bc' := lower h hb hc bc
  have sum : ⟪a,b⟫ + ⟪a,c⟫ + ⟪b,c⟫ < -1 := by
    nlinarith [length3 h ha hb hc,norm_nonneg (a+b+c),deny.2]
  let w := b-c - (⟪a,b⟫-⟪a,c⟫) • a
  have wa : ⟪w,a⟫ = 0 := by
    unfold w
    rw [inner_sub_left,inner_sub_left,real_inner_smul_left,dot_one h ha,
      real_inner_comm a b,real_inner_comm a c]
    ring
  have wb : ⟪w,-b⟫ < 0 := by
    unfold w
    rw [inner_neg_right,inner_sub_left,inner_sub_left,real_inner_smul_left,
      dot_one h hb,real_inner_comm b c]
    nlinarith [mul_nonneg (show 0 ≤ -⟪a,b⟫ by linarith) (show 0 ≤ -⟪a,c⟫ by linarith),
      mul_nonneg (sub_nonneg.mpr ab') (show 0 ≤ -⟪a,b⟫ by linarith)]
  have wc : ⟪w,c⟫ < 0 := by
    unfold w
    rw [inner_sub_left,inner_sub_left,real_inner_smul_left,dot_one h hc]
    nlinarith [mul_nonneg (show 0 ≤ -⟪a,b⟫ by linarith) (show 0 ≤ -⟪a,c⟫ by linarith),
      mul_nonneg (sub_nonneg.mpr ac') (show 0 ≤ -⟪a,c⟫ by linarith)]
  obtain ⟨x,p,q⟩ := along h ha wa (h.sym _ hb) wb hc wc (fun e => bc (neg_eq_iff_eq_neg.mp e))
  have e : x+a+c-(x+ -b) = a+b+c := by abel
  have l := h.sep _ q _ p (by intro eq;exact deny.1 (e.symm.trans (sub_eq_zero.mpr eq)))
  exact deny.2.not_ge (e ▸ l)
end Six
#oma_guard proof Six.triple Six.TripleBound
#print axioms Six.triple
