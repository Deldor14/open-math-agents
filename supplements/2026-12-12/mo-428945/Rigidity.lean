import Simplex
import Guard
open OMA.S_mo_428945 Finset
open scoped RealInnerProductSpace
noncomputable section
namespace Six
open Classical
variable {S D : Finset Space} {a b c x y w : Space}


lemma twelve (a b c : Space) (one : ⟪a,a⟫ = 1) (two : ⟪b,b⟫ = 1)
    (three : ⟪c,c⟫ = 1) (ab : ⟪a,b⟫ = 1/2) (ac : ⟪a,c⟫ = 1/2)
    (bc : ⟪b,c⟫ = 1/2) :
    12 ≤ ({a,-a,b,-b,c,-c,a-b,b-a,a-c,c-a,b-c,c-b} : Finset Space).card := by
  let f : Space → ℝ := fun x => 2 * ⟪a,x⟫ + 6 * ⟪b,x⟫ + 18 * ⟪c,x⟫
  apply le_trans _ (card_image_le (f:=f))
  have ba : ⟪b,a⟫ = 1/2 := by rw [real_inner_comm a b,ab]
  have ca : ⟪c,a⟫ = 1/2 := by rw [real_inner_comm a c,ac]
  have cb : ⟪c,b⟫ = 1/2 := by rw [real_inner_comm b c,bc]
  simp only [image_insert,image_singleton,f,inner_neg_right,inner_sub_right,
    one,two,three,ab,ac,bc,ba,ca,cb]
  norm_num [card_insert_of_notMem]

theorem rigidity : Rigidity := by
  intro S D h
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := simplex h
  obtain ⟨_,_,hd,_⟩ := expose h 0
  refine ⟨hd,a,ha,b,hb,c,hc,ab,ac,bc,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · have ba : ⟪b,a⟫ = 1/2 := by rw [real_inner_comm a b,ab]
    have ca : ⟪c,a⟫ = 1/2 := by rw [real_inner_comm a c,ac]
    have cb : ⟪c,b⟫ = 1/2 := by rw [real_inner_comm b c,bc]
    simp [insert_subset_iff,ha,hb,hc,h.sym _ ha,h.sym _ hb,h.sym _ hc,
      close h ha hb ab,close h ha hc ac,close h hb hc bc,
      close h hb ha ba,close h hc ha ca,close h hc hb cb]
  · rw [hd]
    exact twelve a b c (dot_one h ha) (dot_one h hb) (dot_one h hc) ab ac bc
end Six
#oma_guard proof Six.rigidity Six.Rigidity
#print axioms Six.rigidity
