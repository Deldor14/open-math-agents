import Injection
namespace GridSeam
open SimpleGraph
def allSets (m n : ℕ) : Set (Set (Sym2 (V m n))) :=
 {E | ∃ (x : V m n) (w : (C m n).Walk x x), w.IsHamiltonianCycle ∧ w.edgeSet=E}
private def last (n : ℕ) : Fin (n+3) := ⟨n+2,by omega⟩
private theorem ordinary_step {n} (x : Fin (n+3)) (ne : x≠last n) :
    (x+1).val=x.val+1 := by
  have hh : x.val≠n+2 := fun h => ne (Fin.ext h)
  rw [Fin.val_add,Fin.val_one,Nat.mod_eq_of_lt (by omega)]
private theorem unroll {m n} {E : Set (Sym2 (V m n))} (h : E ∈ allSets m n)
    (miss : ¬hit E (last n)) : E ∈ rectSets m n := by
  obtain ⟨x,w,hw,rfl⟩ := h
  have inside (e) (he : e ∈ w.edges) : e ∈ (R m n).edgeSet := by
    induction e using Sym2.ind with
    | h a b =>
      exact (show (R m n).Adj a b from by
        rcases boxProd_adj.mp (w.adj_of_mem_edges he) with h|⟨hc,eq⟩
        · exact boxProd_adj.mpr (.inl h)
        refine boxProd_adj.mpr (.inr ⟨pathGraph_adj.mpr ?_,eq⟩)
        have dis : a.2-b.2=1 ∨ b.2-a.2=1 := cycleGraph_adj.mp hc
        rcases dis with h|h
        · have step : a.2=b.2+1 := sub_eq_iff_eq_add'.mp h
          have ne : b.2≠last n := fun hb => miss ⟨b,a,by rwa [Sym2.eq_swap],hb,by rw [step,hb]⟩
          exact Or.inr (by rw [step,ordinary_step _ ne])
        · have step : b.2=a.2+1 := sub_eq_iff_eq_add'.mp h
          have ne : a.2≠last n := fun ha => miss ⟨a,b,he,ha,by rw [step,ha]⟩
          exact Or.inl (by rw [step,ordinary_step _ ne]))
  let p := w.transfer (R m n) inside
  refine ⟨x,p,Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨hw.isCycle.transfer inside,?_⟩,trivial,?_⟩
  · exact (w.length_transfer inside).trans hw.length_eq
  · ext e; change e ∈ p.edges ↔ e ∈ w.edges; rw [show p.edges=w.edges from w.edges_transfer inside]
private def shift {m n} (k : Fin (n+3)) : C m n →g C m n where
  toFun := rot k
  map_rel' := by
    intro x y h
    rcases boxProd_adj.mp h with ⟨h,e⟩|⟨h,e⟩
    · exact boxProd_adj.mpr (.inl ⟨h,congrArg (· + k) e⟩)
    · apply boxProd_adj.mpr; right; refine ⟨?_,e⟩
      change (cycleGraph (n+3)).Adj (x.2+k) (y.2+k)
      simpa only [cycleGraph_adj',add_sub_add_right_eq_sub] using h
private theorem turn {m n} {E : Set (Sym2 (V m n))} (h : E∈allSets m n) (k : Fin (n+3)) :
    spun k E ∈ allSets m n := by
  obtain ⟨x,w,hw,rfl⟩ := h
  exact ⟨_,w.map (shift k),hw.map (rot k).bijective,w.edgeSet_map _⟩
private theorem back {m n} (k : Fin (n+3)) (E : Set (Sym2 (V m n))) : spun (-k) (spun k E)=E := by
  unfold spun; rw [Set.image_image]
  have eq : (Sym2.map ⇑(@rot m n (-k)) ∘ Sym2.map ⇑(rot k)) = id := by
    funext e; induction e using Sym2.ind with
    | h a b =>
      simp only [Function.comp_apply,Sym2.map_mk,rot_apply,add_neg_cancel_right,id_eq,Prod.mk.eta]
  change (Sym2.map ⇑(@rot m n (-k)) ∘ Sym2.map ⇑(rot k)) '' E = E
  rw [eq,Set.image_id]
/-- The cut-open cycles are exactly the spanning cycles with some unused seam. -/
theorem cuttable {m n} {E : Set (Sym2 (V m n))} :
    (E ∈ allSets m n ∧ ∃ q, ¬hit E q) ↔ ∃ k F, F ∈ rectSets m n ∧ spun k F=E := by
  constructor
  · rintro ⟨h,q,no⟩
    let k := last n-q
    have eq : q+k=last n := by dsimp [k]; abel
    have missing : ¬hit (spun k E) (last n) := by rw [←eq,hit_spun]; exact no
    exact ⟨-k,spun k E,unroll (turn h k) missing,back k E⟩
  · rintro ⟨k,F,hF,rfl⟩
    obtain ⟨x,w,hw,hwind,eq⟩ := in_cylinder hF k
    refine ⟨⟨x,w,hw,eq⟩,last n+k,?_⟩
    obtain ⟨v,p,hp,_,rfl⟩ := hF
    rw [hit_spun,hit_iff p hp]; change ¬n+2+1<n+3; omega
end GridSeam
