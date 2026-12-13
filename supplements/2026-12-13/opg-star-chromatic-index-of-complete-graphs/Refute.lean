import Grid
import Paths
import Guard

/-!
Credit: @Deldor14. Apply the density grid theorem to the two consecutive
halves of a complete graph. The conclusion concerns the proposed H1 in
PR #256609. The unrestricted star chromatic index question remains open.
-/
namespace StarSum
open Finset

set_option maxHeartbeats 800000 in
theorem obstruction : Obstruction := by
  intro C hC
  obtain ⟨N,hN⟩ := grid 2 C hC
  refine ⟨N,?_⟩
  intro n hn A c count
  let f := fun p : Fin n × Fin n => c s(left p.1,right p.2)
  obtain ⟨x,y,d,hd,step,labels⟩ := hN n hn (Fin A) f count
  have h₁ : (x 1).val = (x 0).val + d := by simpa using (step 1).1
  have h₂ : (x 2).val = (x 0).val + 2*d := by simpa using (step 2).1
  have h₃ : (y 1).val = (y 0).val + d := by simpa using (step 1).2
  let v : Fin 5 → Fin (2*n) := ![left (x 0),right (y 1),left (x 1),right (y 0),left (x 2)]
  have inj : Function.Injective v := by
    intro i j h
    have e := congrArg Fin.val h
    fin_cases i <;> fin_cases j <;> first | rfl | (simp [v,left,right] at e; omega)
  refine ⟨v,inj,(x 0).isLt,(x 1).isLt,(x 2).isLt,Nat.le_add_right _ _,
    Nat.le_add_right _ _,?_,?_,?_,?_⟩
  · simp [v,left,right]; omega
  · simp [v,left,right]; omega
  · exact labels 0 1 1 0 (by decide)
  · change c s(right (y 1),left (x 1)) = c s(right (y 0),left (x 2))
    rw [Sym2.eq_swap (a := right (y 1)),Sym2.eq_swap (a := right (y 0))]
    exact labels 1 1 2 0 (by decide)

theorem no_separated_refinement :
    ¬ OMA.R_opg_star_chromatic_index_of_complete_graphs_R1.H1 := by
  rintro ⟨A,hA⟩
  obtain ⟨N,hN⟩ := obstruction (2*A+1) (by omega)
  let n := N + 1
  obtain ⟨c,hc⟩ := hA (2*n)
  have size : (univ.image (fun p : Fin n × Fin n =>
      (p.1.val + p.2.val, c s(left p.1,right p.2)))).card ≤ (2*A+1)*n := by
    apply le_trans (b := ((range (2*n)) ×ˢ (univ : Finset (Fin A))).card)
    · apply card_le_card
      intro z hz
      obtain ⟨⟨a,b⟩,_,rfl⟩ := mem_image.mp hz
      exact mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),mem_univ _⟩
    · rw [card_product,card_range,card_univ,Fintype.card_fin]
      calc
        _ = 2*A*n := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)
  obtain ⟨v,inj,a,b,e,s,t,p,q,r,u⟩ := hN n (Nat.le_succ _) A c size
  exact hc v inj ⟨p,q⟩ ⟨n-1,.inl ⟨by omega,by omega,by omega,by omega,by omega⟩⟩ ⟨r,u⟩

end StarSum

#oma_guard proof StarSum.obstruction StarSum.Obstruction
#print axioms StarSum.obstruction
#oma_guard disproof StarSum.no_separated_refinement OMA.R_opg_star_chromatic_index_of_complete_graphs_R1.H1
#print axioms StarSum.no_separated_refinement
