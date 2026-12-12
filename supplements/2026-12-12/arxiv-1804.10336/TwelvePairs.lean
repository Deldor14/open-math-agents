import Book
namespace TwelveBook
open OMA.S_arxiv_1804_10336
open scoped BigOperators Classical
abbrev V := Fin 12
def apart (e f : V × V) : Prop := e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2
private theorem apart_swap {e f : V × V} (h : apart e f) : apart f e :=
  ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩
private theorem sym_inj (G : SimpleGraph V) :
    Function.Injective (fun e : DrawingEdge G => s(e.val.1,e.val.2)) := by
  intro e f eq
  rcases Sym2.mk_eq_mk_iff.mp eq with h|h
  · exact Subtype.ext h
  · have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have he := e.property.1
    have hf := f.property.1
    change e.val.1=f.val.2 at h₁
    change e.val.2=f.val.1 at h₂
    omega
theorem pair_cap (G : SimpleGraph V) (reg : G.IsRegularOfDegree 3)
    {m : ℕ} (ix : Fin m ≃ DrawingEdge G) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter fun p =>
      p.1 < p.2 ∧ apart (ix p.1).val (ix p.2).val).card ≤ 117 := by
  classical
  have deg : G.edgeFinset.card = 18 := by
    have h := G.sum_degrees_eq_twice_card_edges
    simp only [reg.degree_eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at h
    change 12 * 3 = 2 * G.edgeFinset.card at h
    omega
  let edge (i : Fin m) := s((ix i).val.1,(ix i).val.2)
  have inh (i) : edge i ∈ G.edgeFinset := by simpa [edge] using (ix i).property.2
  have inj : Function.Injective edge := (sym_inj G).comp ix.injective
  have mcap : m ≤ 18 := by
    rw [←deg,←Fintype.card_fin m]
    simpa only [Fintype.card_coe] using Fintype.card_le_of_embedding (⟨fun i => ⟨edge i,inh i⟩,fun _ _ h => inj (congrArg Subtype.val h)⟩ : Fin m ↪ ↥G.edgeFinset)
  let allp := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => apart (ix p.1).val (ix p.2).val
  have rows (i : Fin m) : (allp.filter fun p => p.1=i).card ≤ 13 := by
    let a := (ix i).val.1
    let b := (ix i).val.2
    have ne : a≠b := (ix i).property.1.ne
    let A := G.incidenceFinset a
    let B := G.incidenceFinset b
    have inter : A ∩ B ⊆ {s(a,b)} := by
      intro e h
      obtain ⟨ha,hb⟩ := Finset.mem_inter.mp h
      simp only [A,B,SimpleGraph.incidenceFinset_eq_filter,Finset.mem_filter] at ha hb
      induction e using Sym2.ind with
      | _ x y =>
        simp only [Sym2.mem_iff] at ha hb
        rcases ha.2 with h|h <;> rcases hb.2 with j|j <;> simp_all [Sym2.eq_swap]
    have small := Finset.card_le_card inter
    simp only [Finset.card_singleton] at small
    have sum := Finset.card_union_add_card_inter A B
    have ca : A.card=3 := (G.card_incidenceFinset_eq_degree a).trans (reg.degree_eq a)
    have cb : B.card=3 := (G.card_incidenceFinset_eq_degree b).trans (reg.degree_eq b)
    have rest : (G.edgeFinset \ (A ∪ B)).card ≤ 13 := by
      rw [Finset.card_sdiff_of_subset (Finset.union_subset (G.incidenceFinset_subset a) (G.incidenceFinset_subset b)),deg]
      change 18 - (A ∪ B).card ≤ 13
      omega
    refine le_trans (Finset.card_le_card_of_injOn (fun p => edge p.2) ?_ ?_) rest
    · intro p hp
      obtain ⟨h,hi⟩ := Finset.mem_filter.mp hp
      have dis := (Finset.mem_filter.mp h).2
      rw [hi] at dis
      have dd : a≠(ix p.2).val.1 ∧ a≠(ix p.2).val.2 ∧ b≠(ix p.2).val.1 ∧ b≠(ix p.2).val.2 := dis
      simp [A,B,SimpleGraph.incidenceFinset_eq_filter,edge,Sym2.mem_iff,dd.1,dd.2.1,dd.2.2.1,dd.2.2.2]
      exact (ix p.2).property.2
    · intro p hp q hq eq
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) (inj eq)
  have bound : allp.card ≤ 234 := calc
    _ = ∑ i : Fin m, (allp.filter fun p => p.1=i).card := Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    _ ≤ ∑ _ : Fin m, 13 := Finset.sum_le_sum (fun i _ => rows i)
    _ ≤ 234 := by simp; omega
  let low := allp.filter fun p => p.1<p.2
  let high := allp.filter fun p => ¬p.1<p.2
  have flip : low.card ≤ high.card := by
    refine Finset.card_le_card_of_injOn Prod.swap ?_ (fun _ _ _ _ h => Prod.swap_injective h)
    intro p hp
    obtain ⟨ha,lt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,apart_swap (Finset.mem_filter.mp ha).2⟩,lt.asymm⟩
  have total : low.card+high.card=allp.card := Finset.card_filter_add_card_filter_not ..
  have eq : ((Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 < p.2 ∧ apart (ix p.1).val (ix p.2).val) = low := by
    ext p; simp [low,allp,and_comm]
  rw [eq]; omega
end TwelveBook
