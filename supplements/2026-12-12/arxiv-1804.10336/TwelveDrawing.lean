import TwelveCount
import TwelvePairs
/-!
The template is the two-page construction of Blažek and Koman. See
Ábrego, Aichholzer, Fernández-Merchant, Ramos and Salazar, arXiv:1206.5669.
Here its exact twelve-position count is verified independently in Lean.
Randomly relabeling the vertices gives a uniform marginal on injective
four-tuples. A cubic graph on 12 vertices has 18 edges and 117 disjoint
unordered edge pairs, so some relabeling has at most eleven crossings.
-/
namespace TwelveBook
open TwoPages OMA.S_arxiv_1804_10336
open scoped BigOperators Classical
private theorem below_twelve {g total c : ℕ} (hg : 0<g) (cap : c≤117)
    (bound : 11880*total ≤ c*(g*1200)) : ¬ g*12≤total := by
  intro hi
  have up := Nat.mul_le_mul_right (g*1200) cap
  have lo := Nat.mul_le_mul_left 11880 hi
  nlinarith only [lo.trans (bound.trans up),hg]

private theorem some_good {Ω I : Type} [Fintype Ω] [Nonempty Ω]
    (cand : Finset I) (hcand : cand.card ≤ 117) (cost : Ω → I → ℕ)
    (each : ∀ i, 11880*(∑ σ : Ω, cost σ i) ≤ Fintype.card Ω*1200) :
    ∃ σ : Ω, (∑ i ∈ cand, cost σ i) ≤ 11 := by
  classical
  have bound : 11880*(∑ σ : Ω, ∑ i ∈ cand, cost σ i) ≤ cand.card*(Fintype.card Ω*1200) := by
    rw [Finset.sum_comm,Finset.mul_sum]
    simpa using Finset.sum_le_sum (s:=cand) (fun i _ => each i)
  by_contra! h
  apply below_twelve Fintype.card_pos hcand bound
  calc
    _ = ∑ _σ : Ω, (12 : ℕ) := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id]
    _ ≤ _ := Finset.sum_le_sum (fun (σ : Ω) _ => h σ)

private theorem same_ends : ∀ a b c d : V, endPair a b = endPair c d →
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by decide +kernel
private theorem disjoint_of_alternate : ∀ a b c d : V,
    alternate (endPair a b) (endPair c d) → apart (a,b) (c,d) := by
  unfold apart
  decide +kernel
/-- The expected number of crossings in the twelve-position two-page drawing is
117 times 150/1485, which is 130/11. -/
theorem twelve_upper (G : SimpleGraph V) (reg : G.IsRegularOfDegree 3) : drawsWithAtMost G 11 := by
  classical
  let m := Fintype.card (DrawingEdge G)
  let ix := Fintype.equivFin (DrawingEdge G)
  let es (i : Fin m) := (ix.symm i).val
  let cost (σ : P) (ij : Fin m × Fin m) := raw (σ (es ij.1).1) (σ (es ij.1).2) (σ (es ij.2).1) (σ (es ij.2).2)
  let cand := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1<p.2 ∧ apart (es p.1) (es p.2)
  have hcand : cand.card ≤ 117 := pair_cap G reg ix.symm
  obtain ⟨σ,hσ⟩ := some_good cand hcand cost (fun ij => point_bound _ _ _ _)
  let keep := cand.filter (fun ij => cost σ ij=1)
  have hk : keep.card ≤ 11 := by
    have h : ∀ ij ∈ cand, (if cost σ ij = 1 then 1 else 0) ≤ cost σ ij := by
      intro ij _; split <;> omega
    exact le_trans (by simpa only [Finset.sum_boole,nsmul_eq_mul,Nat.cast_id,mul_one] using Finset.sum_le_sum h) hσ
  let ord : V ↪ ℤ := ⟨fun v => (σ v).val,by
    intro i j h
    apply σ.injective
    apply Fin.ext
    change ((σ i).val : ℤ) = ((σ j).val : ℤ) at h
    exact_mod_cast h⟩
  let ends (i : Fin m) := endPair (σ (es i).1) (σ (es i).2)
  let sides (i : Fin m) := page (σ (es i).1) (σ (es i).2)
  refine draw_book G ord ix.toEmbedding ends sides ?_ ?_ keep hk ?_
  · intro e
    change endPair (σ (ix.symm (ix e)).val.1) (σ (ix.symm (ix e)).val.2) = _
    rw [ix.symm_apply_apply]
    rfl
  · intro i j lt eq
    rcases same_ends _ _ _ _ eq with ⟨a,b⟩|⟨a,b⟩
    · exact lt.ne (ix.symm.injective (Subtype.ext (Prod.ext (σ.injective a) (σ.injective b))))
    · have h1 := σ.injective a
      have h2 := σ.injective b
      have hi := (ix.symm i).property.1
      have hj := (ix.symm j).property.1
      change (es i).1 < (es i).2 at hi
      change (es j).1 < (es j).2 at hj
      omega
  · intro i j lt hpg alt
    have d := disjoint_of_alternate _ _ _ _ alt
    have sep : apart (es i) (es j) :=
      ⟨fun h => d.1 (congrArg σ h),fun h => d.2.1 (congrArg σ h),
       fun h => d.2.2.1 (congrArg σ h),fun h => d.2.2.2 (congrArg σ h)⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt,sep⟩,if_pos ⟨hpg,alt⟩⟩
end TwelveBook
