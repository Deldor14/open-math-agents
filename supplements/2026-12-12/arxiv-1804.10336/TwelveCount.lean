import TwelveAverage
namespace TwelveBook
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
open CrossPlane
open TwoPages
def endPair (a b : Fin 12) : interval := (min (a.val : ℤ) b.val, max (a.val : ℤ) b.val)
def page (a b : Fin 12) : Bool := (a.val+b.val)%12 < 6
def raw (a b c d : Fin 12) : ℕ :=
  if page a b = page c d ∧ alternate (endPair a b) (endPair c d) then 1 else 0
def weight (q : Q) : ℕ := raw (q 0) (q 1) (q 2) (q 3)
private abbrev Quad := (Fin 12 × Fin 12) × (Fin 12 × Fin 12)
private def good (q : Quad) : Prop :=
  q.1.1≠q.1.2 ∧ q.1.1≠q.2.1 ∧ q.1.1≠q.2.2 ∧ q.1.2≠q.2.1 ∧ q.1.2≠q.2.2 ∧ q.2.1≠q.2.2
private instance (q : Quad) : Decidable (good q) := by unfold good; infer_instance
private abbrev R := {q : Quad // good q}
private def equivQ : R ≃ Q where
  toFun := fun ⟨q,h⟩ => ⟨![q.1.1,q.1.2,q.2.1,q.2.2], by
    rcases h with ⟨ab,ac,ad,bc,bd,cd⟩
    intro i j hh; fin_cases i <;> fin_cases j <;> simp_all⟩
  invFun x := ⟨((x 0,x 1),(x 2,x 3)), x.injective.ne (by decide),x.injective.ne (by decide),
    x.injective.ne (by decide),x.injective.ne (by decide),x.injective.ne (by decide),x.injective.ne (by decide)⟩
  left_inv := fun _ => rfl
  right_inv := by
    intro x; apply Function.Embedding.ext; intro i; fin_cases i <;> rfl
theorem cardQ : Fintype.card Q = 11880 := by
  rw [← Fintype.card_congr equivQ]
  decide +kernel
theorem total : ∑ q : Q, weight q = 1200 := by
  rw [← equivQ.sum_comp weight]
  decide +kernel
private theorem distinct_if_cross : ∀ a b c d, raw a b c d ≠ 0 →
    a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d := by decide +kernel

theorem point_bound (a b c d : Fin 12) :
    11880 * (∑ σ : P, raw (σ a) (σ b) (σ c) (σ d)) ≤ Fintype.card P * 1200 := by
  let v : Fin 4 → Fin 12 := ![a,b,c,d]
  by_cases hv : Function.Injective v
  · have eq := uniform_sum weight ⟨v,hv⟩
    rw [cardQ,total] at eq
    exact eq.le
  · have z (σ : P) : raw (σ a) (σ b) (σ c) (σ d) = 0 := by
      by_contra hn
      obtain ⟨ab,ac,ad,bc,bd,cd⟩ := distinct_if_cross _ _ _ _ hn
      apply hv
      have ab' := σ.injective.ne_iff.mp ab
      have ac' := σ.injective.ne_iff.mp ac
      have ad' := σ.injective.ne_iff.mp ad
      have bc' := σ.injective.ne_iff.mp bc
      have bd' := σ.injective.ne_iff.mp bd
      have cd' := σ.injective.ne_iff.mp cd
      intro i j h
      fin_cases i <;> fin_cases j <;> simp_all [v]
    simp [z]
end TwelveBook
