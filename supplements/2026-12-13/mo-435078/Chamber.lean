import Sites
import Symmetry
open OMA.S_mo_435078
open scoped RealInnerProductSpace
noncomputable section
namespace Caps

def slice (s : ℝ) : Set Space := Metric.sphere 0 1 ∩ {x | ∀ y ∈ sites, ⟪x,y⟫ ≤ s}
def probe := point 1 1 6

lemma compact_slice (s : ℝ) : IsCompact (slice s) := by
  apply (isCompact_sphere _ _).inter_right
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun y => isClosed_iInter fun _ =>
    isClosed_le (continuous_id.inner continuous_const) continuous_const

lemma wall {s : ℝ} {x : Space} (hx : x ∈ slice s)
    (best : IsMaxOn (fun z => ⟪z,probe⟫) (slice s) x)
    (n : Space) (hn : ⟪n,n⟫ = 4) (m : stable n) (hp : 0 < ⟪n,probe⟫) :
    0 ≤ ⟪n,x⟫ := by
  have inside : mir n x ∈ slice s := by
    constructor
    · simpa [Metric.mem_sphere,mir_norm n x hn] using hx.1
    · intro y hy
      rw [mir_dot]
      exact hx.2 _ ⟨mir_centers _ hn m _ hy.1,(mir_norm n y hn).trans hy.2⟩
  have e : ⟪mir n x,probe⟫ ≤ ⟪x,probe⟫ := best inside
  rw [mir,inner_sub_left,real_inner_smul_left] at e
  by_contra! h
  linarith [mul_neg_of_neg_of_pos h hp]

lemma chamber {s : ℝ} (ne : (slice s).Nonempty) :
    ∃ x ∈ slice s, 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ p^2*x 0 + p*x 1 ≤ x 2 := by
  have f : Continuous (fun z : Space => ⟪z,probe⟫) := continuous_id.inner continuous_const
  obtain ⟨x,hx,best⟩ := (compact_slice s).exists_isMaxOn ne f.continuousOn
  have u := wall hx best X (by norm_num [X,square]) stableX (by norm_num [X,probe,point_dot])
  have v := wall hx best Y (by norm_num [Y,square]) stableY (by norm_num [Y,probe,point_dot])
  have w := wall hx best Z (by unfold Z;rw [point_dot];nlinarith [golden]) stableZ
    (by unfold Z probe;rw [point_dot];linarith [p_bounds.1])
  simp only [X,Y,Z,dot,zero,one,two] at u v w
  refine ⟨x,hx,by linarith,by linarith,?_⟩
  linarith only [mul_nonneg p_pos.le w,congrArg (fun r : ℝ => r*x 2) golden]

lemma decompose {x : Space} (hp : 0 ≤ x 0) (hq : 0 ≤ x 1)
    (hz : p^2*x 0 + p*x 1 ≤ x 2) :
    ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ x = a • A + b • F + c • M := by
  refine ⟨x 1,p*x 0,x 2-(p^2*x 0+p*x 1),hq,mul_nonneg p_pos.le hp,sub_nonneg.mpr hz,?_⟩
  apply coord <;> simp [A,F,M]
  · nlinarith [congrArg (fun r : ℝ => r*x 0) golden]
  · ring
end Caps
