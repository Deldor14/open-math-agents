import BoundaryWeights
import Hooks
import PolyStatement
namespace FixedPoly
open OMA.S_arxiv_2211_14909
private theorem collect {n : ℕ} {a : Finset Shape} (h : PolyStatement.collection (n+1) a) :
    a = layer n := Finset.ext fun x => (h x).trans (mem_layer n x).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
private theorem four : (∑ s ∈ layer 3, ∑ t ∈ layer 3, (offsets s t).card) = 893 := by decide +kernel

theorem public_bounds : PolyStatement.bounds := by
  refine ⟨?_,?_,?_,?_⟩
  · intro n m A B hA hB
    rw [collect hA,collect hB]
    exact ⟨Finset.sum_le_sum (fun _ hs => Finset.sum_le_sum (fun _ ht =>
      boundary_lower ((mem_layer ..).mp hs).2 ((mem_layer ..).mp ht).2)),weighted_stacking n m⟩
  · intro A h
    rw [collect (n:=3) h]
    exact four
  · intro n
    have := residual_count n
    omega
  · intro n
    let f (q : {s : Shape // s.card=n+1 ∧ IsPoly s} × Bool) :
        {t : Shape // t.card=n+2 ∧ IsPoly t} :=
      ⟨extend q.1.val q.2, by change (insert (fresh q.1.val q.2) q.1.val).card=_; rw [Finset.card_insert_of_notMem (new_cell _),q.1.property.1],
       extend_poly q.1.property.2 q.2⟩
    have inj : Function.Injective f := by
      rintro ⟨s,a⟩ ⟨t,b⟩ h
      have eq := extend_inj (s.val,a) (t.val,b) (congrArg Subtype.val h)
      have ss : s.val=t.val := congrArg Prod.fst eq
      have ab : a=b := congrArg Prod.snd eq
      exact Prod.ext (Subtype.ext ss) ab
    refine ⟨⟨f,inj⟩,?_⟩
    intro q
    refine ⟨tip q.1.val,tip_mem ⟨0,q.1.property.2.1⟩,?_,rfl⟩
    intro b hb
    rcases (le_height hb).lt_or_eq with lt|eq
    · exact Or.inl lt
    · exact Or.inr ⟨eq,le_tip_at_top hb eq⟩
theorem cumulative_bound : PolyStatement.cumulative := by
  intro n
  have residual := residual_count n
  have lower := residual_lower n
  omega
end FixedPoly
